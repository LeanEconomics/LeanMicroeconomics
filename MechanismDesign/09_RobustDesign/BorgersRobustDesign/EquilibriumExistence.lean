/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.FiniteTypes
import MWGSimultaneousMoveGames.Existence
import Mathlib.Order.Zorn

/-!
# Existence of Bayesian equilibria of finite mechanisms

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 10.5 (pp. 181-182) and
Problem 10.13 (a) (p. 203), which asks for a formal version of the book's proof.

* `exists_equilibrium_extension`: the step of the book's induction. Let `σ₀` be an equilibrium on a
  belief-closed subset `D`, and let `C` be a finite belief-closed subset. Keep the choices of the
  types in `D` fixed. Nash's theorem, applied to the finite game whose players are the types in `C`,
  gives an equilibrium on `D ∪ C`.
* `proposition_10_5_general`: every finite mechanism has a Bayesian equilibrium on every type space
  in which each type vector lies in a finite belief-closed subset.
* `proposition_10_5`: the case of the space of finite types. `problem_10_a` is the same statement.
* `claim_10_6_smallest`: the facts about smallest belief-closed subsets with which the book starts.

The book proceeds by induction on the number of elements of the smallest belief-closed subset. This
is right, also for uncountably many types: in every step the choices for the different smallest
subsets do not interfere, and can be made at the same time with the axiom of choice. Here Zorn's
lemma replaces the induction: a maximal pair of a belief-closed subset and an equilibrium on it must
be an equilibrium for all types.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

/-! ## Compound independent choices -/

theorem bind_weights {X Y : Type*} (μ : Lottery X) (k : X → Lottery Y) (y : Y) :
    (bind μ k).weights y = expect μ fun x => (k x).weights y := by
  classical
  rw [← expect_single, expect_bind]
  simp only [expect_single]

theorem bind_const {X Y : Type*} (μ : Lottery X) (ν : Lottery Y) : bind μ (fun _ => ν) = ν :=
  lottery_ext_expect fun f => by rw [expect_bind, expect_const]

variable {ι : Type*} {Θ T S : ι → Type*} {A : Type*} [Fintype ι] [DecidableEq ι]

/-- For every agent `j` and every type `x` in the finite set `K j` a strategy is drawn from
`m (j, x)`, independently. If only the strategies of the types `τ j` are used, and are transformed
with the kernels `κ`, the result is a vector of independent draws. -/
theorem independent_bind {K : ι → Type*} [∀ j, Fintype (K j)] [DecidableEq (Σ j, K j)]
    [∀ j, Finite (S j)] (m : (p : Σ j, K j) → Lottery (S p.1))
    (κ : (p : Σ j, K j) → S p.1 → Lottery (S p.1)) (τ : (j : ι) → K j) :
    independent (fun j => bind (m ⟨j, τ j⟩) (κ ⟨j, τ j⟩)) =
      bind (independent m) fun s => independent fun j => κ ⟨j, τ j⟩ (s ⟨j, τ j⟩) := by
  classical
  have := fun j => Fintype.ofFinite (S j)
  refine Convexity.StdSimplex.ext (Finsupp.ext fun t => ?_)
  let φ : (p : Σ j, K j) → S p.1 → ℝ :=
    fun p y => if p.2 = τ p.1 then (κ p y).weights (t p.1) else 1
  have h1 : ∀ s : (p : Σ j, K j) → S p.1,
      ∏ j, (κ ⟨j, τ j⟩ (s ⟨j, τ j⟩)).weights (t j) = ∏ p, φ p (s p) := by
    intro s
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [φ]
    rw [Finset.prod_ite_eq' Finset.univ (τ j) fun x => (κ ⟨j, x⟩ (s ⟨j, x⟩)).weights (t j)]
    simp
  rw [bind_weights, expect_eq_sum]
  simp only [independent_weights, h1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (p : Σ j, K j) y => (m p).weights y * φ p y, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_eq_single (τ j)]
  · rw [bind_weights, expect_eq_sum]
    simp [φ]
  · intro x _ hx
    simp [φ, hx]
  · simp

/-! ## Expected utility depends only on the types which are considered possible -/

variable {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T} {M : Mechanism S A}

/-- On a belief-closed subset expected utility depends only on the strategies of the types in this
subset. -/
theorem interimUtility_congr {D : (i : ι) → Set (T i)} (hD : 𝒯.IsBeliefClosed D)
    {σ σ' : StrategyProfile T S} (h : ∀ i, ∀ x ∈ D i, σ i x = σ' i x) {i : ι} {x : T i}
    (hx : x ∈ D i) (ν : Lottery (S i)) :
    interimUtility u 𝒯 M σ i x ν = interimUtility u 𝒯 M σ' i x ν := by
  rw [TypeSpace.isBeliefClosed_iff] at hD
  refine expect_congr fun η hη => ?_
  have : σ.atOthers i η = σ'.atOthers i η := funext fun j => h j _ (hD i x hx η hη j)
  rw [this]

/-- Expected utility from a strategy does not depend on the strategies of the own types. -/
theorem interimUtility_congr_others {σ σ' : StrategyProfile T S} {i : ι}
    (h : ∀ j, j ≠ i → σ j = σ' j) (x : T i) (ν : Lottery (S i)) :
    interimUtility u 𝒯 M σ i x ν = interimUtility u 𝒯 M σ' i x ν := by
  have : σ.atOthers i = σ'.atOthers i :=
    funext fun η => funext fun j => congrFun (h j j.2) (η j)
  unfold interimUtility
  rw [this]

/-- The expected utility of a type which plays his own strategy. -/
theorem interimUtility_self (σ : StrategyProfile T S) (i : ι) (x : T i) :
    interimUtility u 𝒯 M σ i x (σ i x) = expect (𝒯.belief i x) fun η =>
      expect (independent (σ.at (combine i x η))) fun s =>
        expect (M.outcome s) fun a => u i a (𝒯.payoffTypes (combine i x η)) := by
  unfold interimUtility
  simp only [← StrategyProfile.at_combine, Mechanism.mixedOutcome, expect_bind]

/-! ## The game played by the types of a finite belief-closed subset -/

omit [Fintype ι] [DecidableEq ι] in
/-- The strategies used in the step of the proof: the types in `C` which are not in `D` play
according to `m`, all other types according to `σ₀`. -/
noncomputable def patch (σ₀ : StrategyProfile T S) (D C : (i : ι) → Set (T i))
    (m : (p : Σ i, C i) → Lottery (S p.1)) : StrategyProfile T S := by
  classical
  exact fun i x => if h : x ∈ C i then
    bind (m ⟨i, x, h⟩) (if x ∈ D i then fun _ => σ₀ i x else dirac) else σ₀ i x

omit [Fintype ι] [DecidableEq ι] in
theorem patch_of_mem {σ₀ : StrategyProfile T S} {D C : (i : ι) → Set (T i)}
    {m : (p : Σ i, C i) → Lottery (S p.1)} {i : ι} {x : T i} (hx : x ∈ D i) :
    patch σ₀ D C m i x = σ₀ i x := by
  unfold patch
  by_cases h : x ∈ C i
  · simp only [h, hx, ↓reduceDIte, ↓reduceIte, bind_const]
  · simp only [h, ↓reduceDIte]

omit [Fintype ι] [DecidableEq ι] in
theorem patch_of_notMem {σ₀ : StrategyProfile T S} {D C : (i : ι) → Set (T i)}
    {m : (p : Σ i, C i) → Lottery (S p.1)} {i : ι} {x : T i} (hx : x ∉ D i) (hC : x ∈ C i) :
    patch σ₀ D C m i x = m ⟨i, x, hC⟩ := by
  unfold patch
  simp only [hC, hx, ↓reduceDIte, ↓reduceIte, bind_dirac]

/-- Expected utility in the finite game: the types in `C` draw their strategies independently. -/
theorem interimUtility_patch {D C : (i : ι) → Set (T i)} (hC : 𝒯.IsBeliefClosed C)
    [∀ i, Fintype (C i)] [DecidableEq (Σ i, C i)] [∀ i, Finite (S i)] (σ₀ : StrategyProfile T S)
    (m : (p : Σ i, C i) → Lottery (S p.1)) (i : ι) (x : C i) :
    interimUtility u 𝒯 M (patch σ₀ D C m) i x (patch σ₀ D C m i x) =
      expect (independent m) fun s =>
        interimUtility u 𝒯 M (patch σ₀ D C fun p => dirac (s p)) i x
          (patch σ₀ D C (fun p => dirac (s p)) i x) := by
  classical
  rw [TypeSpace.isBeliefClosed_iff] at hC
  simp only [interimUtility_self]
  rw [expect_comm]
  refine expect_congr fun η hη => ?_
  -- all types which occur are in `C`
  have hτ : ∀ j, combine i (x : T i) η j ∈ C j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · rw [combine_ne _ _ _ hj]; exact hC i x x.2 η hη ⟨j, hj⟩
  let κ : (p : Σ j, C j) → S p.1 → Lottery (S p.1) :=
    fun p => if (p.2 : T p.1) ∈ D p.1 then fun _ => σ₀ p.1 p.2 else dirac
  have h1 : ∀ m' : (p : Σ j, C j) → Lottery (S p.1), (patch σ₀ D C m').at (combine i x η) =
      fun j => bind (m' ⟨j, _, hτ j⟩) (κ ⟨j, _, hτ j⟩) := by
    intro m'
    funext j
    simp only [StrategyProfile.at, patch, hτ j, ↓reduceDIte, κ]
  have h2 := independent_bind m κ fun j => ⟨_, hτ j⟩
  simp only [h1, dirac_bind]
  rw [h2, expect_bind]

/-- **The induction step of the proof of Proposition 10.5** (Börgers, p. 182). Let the strategies
`σ₀` be an equilibrium on the belief-closed subset `D`, and let `C` be a finite belief-closed
subset. Then there is an equilibrium on `D ∪ C` in which the types in `D` play according to `σ₀`. -/
theorem exists_equilibrium_extension [∀ i, Finite (S i)] {σ₀ : StrategyProfile T S}
    {D C : (i : ι) → Set (T i)} (hD : 𝒯.IsBeliefClosed D)
    (h₀ : IsBayesianEquilibriumOn u 𝒯 M σ₀ D) (hC : 𝒯.IsBeliefClosed C)
    (hfin : ∀ i, (C i).Finite) :
    ∃ σ : StrategyProfile T S, (∀ i, ∀ x ∈ D i, σ i x = σ₀ i x) ∧
      IsBayesianEquilibriumOn u 𝒯 M σ fun i => D i ∪ C i := by
  classical
  have := fun i => Fintype.ofFinite (S i)
  have := fun i => (hfin i).fintype
  have := M.nonempty
  -- the game in which every type in `C` is a player
  let N : MWG.NoncooperativeGames.NormalForm (Σ i, C i) fun p => S p.1 :=
    { payoff := fun p s => interimUtility u 𝒯 M (patch σ₀ D C fun q => dirac (s q)) p.1 p.2
        (patch σ₀ D C (fun q => dirac (s q)) p.1 p.2) }
  have hN : ∀ (m : (p : Σ i, C i) → Lottery (S p.1)) (p : Σ i, C i),
      N.mixedPayoff (fun q => (m q).weights) p =
        interimUtility u 𝒯 M (patch σ₀ D C m) p.1 p.2 (patch σ₀ D C m p.1 p.2) := by
    intro m p
    rw [interimUtility_patch hC, expect_eq_sum]
    rfl
  obtain ⟨w, hw, hnash⟩ := MWG.SimultaneousMoveGames.proposition_8_D_2 N
  let m : (p : Σ i, C i) → Lottery (S p.1) := fun p => lotteryOf (w p) (hw p).1 (hw p).2
  refine ⟨patch σ₀ D C m, fun i x hx => patch_of_mem hx,
    isBayesianEquilibriumOn_iff_pure.2 fun i x hx s => ?_⟩
  by_cases hxD : x ∈ D i
  · have hcongr : ∀ i, ∀ x ∈ D i, patch σ₀ D C m i x = σ₀ i x := fun i x hx => patch_of_mem hx
    rw [interimUtility_congr hD hcongr hxD, interimUtility_congr hD hcongr hxD, hcongr i x hxD]
    exact h₀ i x hxD _
  · have hxC : x ∈ C i := hx.resolve_left hxD
    let p : Σ i, C i := ⟨i, x, hxC⟩
    have h1 := hnash p (dirac s).weights
      ⟨fun _ => Convexity.StdSimplex.weights_nonneg _, (dirac s).total_of_fintype⟩
    have h2 : Function.update w p ⇑(dirac s).weights =
        fun q => ⇑(Function.update m p (dirac s) q).weights := by
      funext q
      by_cases hq : q = p
      · subst hq; simp
      · rw [Function.update_of_ne hq, Function.update_of_ne hq]; rfl
    rw [h2, hN, show w = fun q => ⇑(m q).weights from rfl, hN] at h1
    have h3 : patch σ₀ D C (Function.update m p (dirac s)) i x = dirac s := by
      rw [patch_of_notMem hxD hxC]
      exact Function.update_self p (dirac s) m
    have h4 : ∀ j, j ≠ i →
        patch σ₀ D C (Function.update m p (dirac s)) j = patch σ₀ D C m j := by
      intro j hj
      funext y
      unfold patch
      by_cases hy : y ∈ C j
      · have hne : (⟨j, y, hy⟩ : Σ i, C i) ≠ p := fun h => hj (congrArg Sigma.fst h)
        simp only [hy, ↓reduceDIte, Function.update_of_ne hne]
      · simp only [hy, ↓reduceDIte]
    change interimUtility u 𝒯 M _ i x (patch σ₀ D C (Function.update m p (dirac s)) i x) ≤ _ at h1
    rw [h3, interimUtility_congr_others h4] at h1
    exact h1

/-! ## Proposition 10.5 -/

/-- **Proposition 10.5** (Börgers, pp. 181-182) for every type space with the property which the
proof uses: if every type vector lies in a finite belief-closed subset, then every finite mechanism
has a Bayesian equilibrium in mixed strategies. The sets of types may be infinite, also
uncountable. -/
theorem proposition_10_5_general [∀ i, Finite (S i)] (h𝒯 : 𝒯.IsLocallyFinite)
    (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A) :
    ∃ σ : StrategyProfile T S, IsBayesianEquilibrium u 𝒯 M σ := by
  classical
  -- equilibria on belief-closed subsets, ordered by extension
  let P := {p : ((i : ι) → Set (T i)) × StrategyProfile T S //
    𝒯.IsBeliefClosed p.1 ∧ IsBayesianEquilibriumOn u 𝒯 M p.2 p.1}
  let r : P → P → Prop := fun p q =>
    (∀ i, p.1.1 i ⊆ q.1.1 i) ∧ ∀ i, ∀ x ∈ p.1.1 i, q.1.2 i x = p.1.2 i x
  let σ₁ : StrategyProfile T S := fun i _ => dirac (M.nonempty i).some
  obtain ⟨p, hp⟩ : ∃ p : P, ∀ q, r p q → r q p := by
    refine exists_maximal_of_chains_bounded (r := r) (fun c hc => ?_) fun {p q s} hpq hqs =>
      ⟨fun i => (hpq.1 i).trans (hqs.1 i), fun i x hx =>
        (hqs.2 i x (hpq.1 i hx)).trans (hpq.2 i x hx)⟩
    -- the union of a chain
    let D : (i : ι) → Set (T i) := fun i => ⋃ p : c, p.1.1.1 i
    let σ : StrategyProfile T S := fun i x =>
      if h : ∃ p : c, x ∈ p.1.1.1 i then h.choose.1.1.2 i x else σ₁ i x
    have hσ : ∀ p ∈ c, ∀ i, ∀ x ∈ p.1.1 i, σ i x = p.1.2 i x := by
      intro p hpc i x hx
      have h : ∃ p : c, x ∈ p.1.1.1 i := ⟨⟨p, hpc⟩, hx⟩
      have h1 : σ i x = h.choose.1.1.2 i x := by simp only [σ, h, ↓reduceDIte]
      rw [h1]
      by_cases heq : h.choose.1 = p
      · rw [heq]
      · rcases hc h.choose.2 hpc heq with h2 | h2
        · exact (h2.2 i x h.choose_spec).symm
        · exact h2.2 i x hx
    refine ⟨⟨(D, σ), TypeSpace.isBeliefClosed_iUnion fun p : c => p.1.2.1, ?_⟩, fun p hpc =>
      ⟨fun i x hx => Set.mem_iUnion.2 ⟨⟨p, hpc⟩, hx⟩, hσ p hpc⟩⟩
    intro i x hx ν
    obtain ⟨⟨p, hpc⟩, hx⟩ := Set.mem_iUnion.1 hx
    change interimUtility u 𝒯 M σ i x ν ≤ interimUtility u 𝒯 M σ i x (σ i x)
    rw [interimUtility_congr p.2.1 (hσ p hpc) hx, interimUtility_congr p.2.1 (hσ p hpc) hx,
      hσ p hpc i x hx]
    exact p.2.2 i x hx ν
  -- a maximal equilibrium is an equilibrium for all types
  refine ⟨p.1.2, fun i x ν => ?_⟩
  obtain ⟨C, hC, hfin, hmem⟩ := h𝒯 (Function.update (fun j => (𝒯.nonempty j).some) i x)
  obtain ⟨σ, hσ, heq⟩ := exists_equilibrium_extension p.2.1 p.2.2 hC hfin
  have hclosed : 𝒯.IsBeliefClosed fun i => p.1.1 i ∪ C i := by
    have h1 := p.2.1
    rw [TypeSpace.isBeliefClosed_iff] at h1 hC ⊢
    rintro i x (hx | hx) η hη j
    exacts [Or.inl (h1 i x hx η hη j), Or.inr (hC i x hx η hη j)]
  have h1 := (hp ⟨(_, σ), hclosed, heq⟩ ⟨fun i => Set.subset_union_left, hσ⟩).1 i
  have hx : x ∈ C i := by simpa using hmem i
  exact p.2.2 i x (h1 (Or.inr hx)) ν

/-- **Proposition 10.5** (Börgers, p. 181). Every finite mechanism has at least one Bayesian
equilibrium in mixed strategies on the space of finite types. -/
theorem proposition_10_5 [∀ i, Finite (S i)] (hΘ : ∀ i, Nonempty (Θ i))
    (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A) :
    ∃ σ : StrategyProfile (FiniteType Θ) S, IsBayesianEquilibrium u (finiteTypes hΘ) M σ :=
  proposition_10_5_general finiteTypes_isLocallyFinite u M

/-- Every finite mechanism has a Bayesian equilibrium on every finite type space. -/
theorem proposition_10_5_finite [∀ i, Finite (S i)] [∀ i, Finite (T i)] (𝒯 : TypeSpace Θ T)
    (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A) :
    ∃ σ : StrategyProfile T S, IsBayesianEquilibrium u 𝒯 M σ :=
  proposition_10_5_general 𝒯.isLocallyFinite_of_finite u M

/-- **Problem 10.13 (a)** (Börgers, p. 203): a complete proof of Proposition 10.5, for the space of
finite types. -/
theorem problem_10_a [∀ i, Finite (S i)] (hΘ : ∀ i, Nonempty (Θ i))
    (u : ι → A → ((i : ι) → Θ i) → ℝ) (M : Mechanism S A) :
    ∃ σ : StrategyProfile (FiniteType Θ) S, IsBayesianEquilibrium u (finiteTypes hΘ) M σ :=
  proposition_10_5 hΘ u M

/-! ## Smallest belief-closed subsets -/

omit [Fintype ι] [DecidableEq ι] in
/-- The intersection of belief-closed subsets is belief-closed (Börgers, p. 181). -/
theorem isBeliefClosed_iInter {K : Type*} {C : K → (i : ι) → Set (T i)}
    (h : ∀ k, 𝒯.IsBeliefClosed (C k)) : 𝒯.IsBeliefClosed fun i => ⋂ k, C k i := by
  simp only [TypeSpace.isBeliefClosed_iff] at h ⊢
  exact fun i x hx η hη j => Set.mem_iInter.2 fun k => h k i x (Set.mem_iInter.1 hx k) η hη j

omit [Fintype ι] [DecidableEq ι] in
/-- The intersection of all belief-closed subsets which contain the type vector `τ`. -/
def smallestClosed (𝒯 : TypeSpace Θ T) (τ : (i : ι) → T i) (i : ι) : Set (T i) :=
  ⋂ C : {C : (i : ι) → Set (T i) // 𝒯.IsBeliefClosed C ∧ ∀ i, τ i ∈ C i}, C.1 i

omit [Fintype ι] [DecidableEq ι] in
/-- There is a smallest belief-closed subset which contains the type vector `τ`; it is finite if `τ`
lies in some finite belief-closed subset (Börgers, p. 181). -/
theorem claim_10_6_smallest (𝒯 : TypeSpace Θ T) (τ : (i : ι) → T i) :
    𝒯.IsBeliefClosed (smallestClosed 𝒯 τ) ∧ (∀ i, τ i ∈ smallestClosed 𝒯 τ i) ∧
      (∀ C : (i : ι) → Set (T i), 𝒯.IsBeliefClosed C → (∀ i, τ i ∈ C i) →
        ∀ i, smallestClosed 𝒯 τ i ⊆ C i) ∧
      (𝒯.IsLocallyFinite → ∀ i, (smallestClosed 𝒯 τ i).Finite) := by
  have hmin : ∀ C : (i : ι) → Set (T i), 𝒯.IsBeliefClosed C → (∀ i, τ i ∈ C i) →
      ∀ i, smallestClosed 𝒯 τ i ⊆ C i := fun C hC hτ i => Set.iInter_subset_of_subset
    ⟨C, hC, hτ⟩ subset_rfl
  refine ⟨isBeliefClosed_iInter fun C => C.2.1, fun i => Set.mem_iInter.2 fun C => C.2.2 i, hmin,
    fun h i => ?_⟩
  obtain ⟨C, hC, hfin, hτ⟩ := h τ
  exact (hfin i).subset (hmin C hC hτ i)

/-- Strategies are a Bayesian equilibrium if and only if for every type vector they are an
equilibrium on the smallest belief-closed subset which contains it (Börgers, pp. 181-182). -/
theorem claim_10_6_equilibrium_iff (𝒯 : TypeSpace Θ T) (σ : StrategyProfile T S) :
    IsBayesianEquilibrium u 𝒯 M σ ↔
      ∀ τ, IsBayesianEquilibriumOn u 𝒯 M σ (smallestClosed 𝒯 τ) := by
  refine ⟨fun h τ i x _ => h i x, fun h i x => ?_⟩
  refine h (Function.update (fun j => (𝒯.nonempty j).some) i x) i x ?_
  simpa using (claim_10_6_smallest 𝒯 (Function.update (fun j => (𝒯.nonempty j).some) i x)).2.1 i

end Borgers.RobustDesign
