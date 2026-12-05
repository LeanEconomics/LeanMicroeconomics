/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Balanced
import MWGWelfareTheorems.Appendix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.Compact

/-!
# Markets with transferable payoff (O&R, §13.4.1–13.4.2, pp. 263–265)

* **Definition** (pp. 263–264): a market with transferable payoff `⟨N, ℓ, (ωᵢ), (fᵢ)⟩`
  (`TPMarket`): finitely many agents, `ℓ ≥ 1` input goods, endowments `ωᵢ ∈ ℝ^ℓ_+` and
  continuous, nondecreasing, concave production functions `fᵢ : ℝ^ℓ_+ → ℝ_+` (bundles are
  `Fin ℓ → ℝ`, the orthant is MWG's `nonnegOrthant`). Allocations (`TPMarket.IsAllocation`);
  the `S`-allocations `TPMarket.allocSet` (profiles indexed by `U`, zero off `S`); the
  associated TU game (264.1) `v(S) = max ∑_{i ∈ S} fᵢ(zᵢ)` (`TPMarket.game`, `eq_264_1`)
  and the core of a market (`TPMarket.core`).
* `claim_13_4_a`: the maximum in (264.1) is attained (the `S`-allocations form a nonempty
  compact set and the objective is continuous on it); `v(S) ≥ 0`
  (`claim_13_4_a_nonneg`); the game is superadditive (`claim_13_4_a_superadditive`) and
  hence cohesive (`TPMarket.game_isCohesive`).
* **Proposition 264.2**: every market with transferable payoff has a nonempty core
  (`proposition_264_2`): the game is balanced (`TPMarket.game_isBalanced`, the book's
  argument: average the optimal `S`-allocations with the balancing weights and apply
  Jensen's inequality), then Proposition 262.1.
* The markets with `ℓ = 2` and `fᵢ(a, b) = min {a, b}` (`minMarket`), with
  `v(S) = min {∑_S ωᵢ₁, ∑_S ωᵢ₂}` (`minMarket_worth`). **Example 265.1**: with `ωᵢ = (1, 0)`
  on `K` and `(0, 1)` on `M`, `v(S) = min {|K ∩ S|, |M ∩ S|}` (`example_265_1_a`), the core is
  nonempty (`example_265_1_b`), and for `|K| < |M|` it is the single profile "`1` on `K`, `0`
  on `M`" (`example_265_1_c`, through Example 260.1). **Exercise 265.2**: the coalitional
  form (`exercise_265_2_a_worth`) and the core `{(0, 0, 1, 1, 1)}` (`exercise_265_2_a`); the
  syndicate game (`syndicateGame`), its core (`exercise_265_2_b_core`), and the answer: the
  syndicate gets at most `3`, what its members already get together without it, and can get
  less (`exercise_265_2_b`). The interpretation is verbal.

The remarks of p. 264 on gains from cooperation and on the role of the assumptions
(`claim_13_4_b`) are verbal.
-/

namespace OR.Core

/-- Membership in the nonnegative orthant `ℝ^ℓ_+` (MWG's `nonnegOrthant`). -/
theorem market_mem_orthant_iff {ℓ : ℕ} {z : Fin ℓ → ℝ} :
    z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ ↔ ∀ k, 0 ≤ z k := Iff.rfl

/-! ### Definition: markets with transferable payoff -/

/-- **Definition** (O&R, pp. 263–264). A market with transferable payoff
`⟨N, ℓ, (ωᵢ), (fᵢ)⟩`: a finite set `N` of agents, a positive number `ℓ` of input goods, for
each agent an endowment `ωᵢ ∈ ℝ^ℓ_+` and a continuous, nondecreasing and concave production
function `fᵢ : ℝ^ℓ_+ → ℝ_+` (the data off `N` are irrelevant). -/
structure TPMarket (U : Type*) (ℓ : ℕ) where
  /-- The (finite) set of agents. -/
  N : Finset U
  /-- The number of input goods is a positive integer. -/
  hℓ : 0 < ℓ
  /-- The endowments. -/
  ω : U → Fin ℓ → ℝ
  /-- Endowments are input vectors (in `ℝ^ℓ_+`). -/
  ω_mem : ∀ i ∈ N, ω i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ
  /-- The production functions. -/
  f : U → (Fin ℓ → ℝ) → ℝ
  /-- Production functions take values in `ℝ_+`. -/
  f_nonneg : ∀ i ∈ N, ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, 0 ≤ f i z
  /-- Production functions are continuous on `ℝ^ℓ_+`. -/
  f_cont : ∀ i ∈ N, ContinuousOn (f i) (MWG.ConsumerChoice.nonnegOrthant ℓ)
  /-- Production functions are nondecreasing. -/
  f_mono : ∀ i ∈ N, ∀ z ∈ MWG.ConsumerChoice.nonnegOrthant ℓ, ∀ z', z ≤ z' → f i z ≤ f i z'
  /-- Production functions are concave on `ℝ^ℓ_+`. -/
  f_concave : ∀ i ∈ N, ConcaveOn ℝ (MWG.ConsumerChoice.nonnegOrthant ℓ) (f i)

/-- **Definition** (O&R, p. 264). The `S`-allocations: input vectors `(zᵢ)_{i ∈ S}` with
`∑_{i ∈ S} zᵢ = ∑_{i ∈ S} ωᵢ` (as profiles on `U`, set to `0` off `S`). -/
def TPMarket.allocSet {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) :
    Set (U → Fin ℓ → ℝ) :=
  {z | (∀ i ∈ S, z i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ) ∧ (∀ i, i ∉ S → z i = 0) ∧
    ∑ i ∈ S, z i = ∑ i ∈ S, M.ω i}

/-- **Definition** (O&R, p. 264). An allocation: a profile of input vectors with
`∑_{i ∈ N} zᵢ = ∑_{i ∈ N} ωᵢ`. -/
def TPMarket.IsAllocation {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (z : U → Fin ℓ → ℝ) : Prop :=
  z ∈ M.allocSet M.N

/-- The total output `∑_{i ∈ S} fᵢ(zᵢ)` of the members of `S`. -/
def TPMarket.output {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U)
    (z : U → Fin ℓ → ℝ) : ℝ :=
  ∑ i ∈ S, M.f i (z i)

/-- **(264.1)** (O&R, p. 264). The worth of `S`: the maximal total output of `S` over its
`S`-allocations (a supremum, attained by `claim_13_4_a`). -/
noncomputable def TPMarket.worth {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) : ℝ :=
  sSup (M.output S '' M.allocSet S)

/-- The worth is the output of an `S`-allocation that maximises the output. -/
theorem TPMarket.worth_eq_of_max {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {S : Finset U}
    {z : U → Fin ℓ → ℝ} (hz : z ∈ M.allocSet S)
    (hmax : ∀ z' ∈ M.allocSet S, M.output S z' ≤ M.output S z) :
    M.worth S = M.output S z :=
  IsGreatest.csSup_eq ⟨⟨z, hz, rfl⟩, by rintro _ ⟨z', hz', rfl⟩; exact hmax z' hz'⟩

/-- The empty coalition has worth `0`. -/
theorem TPMarket.worth_empty {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) : M.worth ∅ = 0 := by
  have h0 : (0 : U → Fin ℓ → ℝ) ∈ M.allocSet ∅ :=
    ⟨fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ => rfl, by simp⟩
  rw [M.worth_eq_of_max h0 fun z' _ => by simp [TPMarket.output]]
  simp [TPMarket.output]

/-- The endowments restricted to `S` form an `S`-allocation. -/
theorem TPMarket.allocSet_nonempty {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) {S : Finset U}
    (hS : S ⊆ M.N) : (M.allocSet S).Nonempty := by
  classical
  refine ⟨fun i => if i ∈ S then M.ω i else 0, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [hi, ↓reduceIte]
    exact M.ω_mem i (hS hi)
  · simp [hi]
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]

/-- The `S`-allocations form a compact set (closed, and inside the box `[0, ∑_S ωᵢ]^U`). -/
theorem TPMarket.isCompact_allocSet {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) :
    IsCompact (M.allocSet S) := by
  have h1 : IsClosed {z : U → Fin ℓ → ℝ |
      ∀ i ∈ S, z i ∈ MWG.ConsumerChoice.nonnegOrthant ℓ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      MWG.WelfareTheorems.isClosed_nonnegOrthant.preimage (continuous_apply i)
  have h2 : IsClosed {z : U → Fin ℓ → ℝ | ∀ i, i ∉ S → z i = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have h3 : IsClosed {z : U → Fin ℓ → ℝ | ∑ i ∈ S, z i = ∑ i ∈ S, M.ω i} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have hcl : IsClosed (M.allocSet S) := h1.inter (h2.inter h3)
  refine (isCompact_univ_pi fun _ => isCompact_Icc
    (a := (0 : Fin ℓ → ℝ)) (b := ∑ i ∈ S, M.ω i)).of_isClosed_subset hcl ?_
  rintro z ⟨hz0, hzout, hzsum⟩
  have hz0' : ∀ j ∈ S, (0 : Fin ℓ → ℝ) ≤ z j := fun j hj => Pi.le_def.2 (hz0 j hj)
  refine Set.mem_univ_pi.2 fun i => ?_
  by_cases hi : i ∈ S
  · refine ⟨hz0' i hi, ?_⟩
    rw [← hzsum]
    exact Finset.single_le_sum hz0' hi
  · rw [hzout i hi]
    refine ⟨le_rfl, ?_⟩
    rw [← hzsum]
    exact Finset.sum_nonneg hz0'

/-- The total output of `S` is continuous on the `S`-allocations. -/
theorem TPMarket.continuousOn_output {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) {S : Finset U}
    (hS : S ⊆ M.N) : ContinuousOn (M.output S) (M.allocSet S) := by
  unfold TPMarket.output
  exact continuousOn_finsetSum _ fun i hi =>
    (M.f_cont i (hS hi)).comp (continuous_apply i).continuousOn fun z hz => hz.1 i hi

/-- **Claim** (O&R, §13.4, p. 264). The maximum in (264.1) is attained: for `S ⊆ N` some
`S`-allocation has total output `v(S)`, and no `S`-allocation produces more. -/
theorem claim_13_4_a {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {S : Finset U} (hS : S ⊆ M.N) :
    ∃ z ∈ M.allocSet S, M.output S z = M.worth S ∧
      ∀ z' ∈ M.allocSet S, M.output S z' ≤ M.worth S := by
  obtain ⟨z, hz, hmax⟩ := (M.isCompact_allocSet S).exists_isMaxOn (M.allocSet_nonempty hS)
    (M.continuousOn_output hS)
  have hmax' := isMaxOn_iff.1 hmax
  have hw := M.worth_eq_of_max hz hmax'
  exact ⟨z, hz, hw.symm, fun z' hz' => hw ▸ hmax' z' hz'⟩

/-- **Claim** (O&R, §13.4, p. 264). Worths are nonnegative (production functions take values
in `ℝ_+`). -/
theorem claim_13_4_a_nonneg {U : Type*} {ℓ : ℕ} {M : TPMarket U ℓ} {S : Finset U}
    (hS : S ⊆ M.N) : 0 ≤ M.worth S := by
  obtain ⟨z, hz, hzv, -⟩ := claim_13_4_a hS
  rw [← hzv]
  exact Finset.sum_nonneg fun i hi => M.f_nonneg i (hS hi) (z i) (hz.1 i hi)

/-- **Definition** (O&R, p. 264). The coalitional game `⟨N, v⟩` of a market, with `v` given by
(264.1). -/
noncomputable def TPMarket.game {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) : TUGame U where
  N := M.N
  v := M.worth
  v_empty := M.worth_empty

/-- **(264.1)** (O&R, p. 264). The worth of a coalition in the game of a market. -/
theorem eq_264_1 {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) (S : Finset U) :
    M.game.v S = sSup ((fun z => ∑ i ∈ S, M.f i (z i)) '' M.allocSet S) := rfl

/-- **Definition** (O&R, p. 264). The core of a market is the core of its game. -/
def TPMarket.core {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) : Set (U → ℝ) :=
  M.game.core

/-- **Claim** (O&R, §13.4, p. 264). The game of a market is superadditive: disjoint coalitions
can pool their optimal allocations. -/
theorem claim_13_4_a_superadditive {U : Type*} [DecidableEq U] {ℓ : ℕ} (M : TPMarket U ℓ) :
    M.game.IsSuperadditive := by
  intro S T hS hT hST
  obtain ⟨zS, hzS, hzSv, -⟩ := claim_13_4_a (M := M) hS.2
  obtain ⟨zT, hzT, hzTv, -⟩ := claim_13_4_a (M := M) hT.2
  obtain ⟨-, -, -, hmax⟩ := claim_13_4_a (M := M) (Finset.union_subset hS.2 hT.2)
  have hTS : ∀ i ∈ T, i ∉ S := fun i hi hiS => Finset.disjoint_left.1 hST hiS hi
  set z : U → Fin ℓ → ℝ := fun i => if i ∈ S then zS i else zT i with hz
  have ezS : ∀ i ∈ S, z i = zS i := fun i hi => by simp [hz, hi]
  have ezT : ∀ i ∈ T, z i = zT i := fun i hi => by simp [hz, hTS i hi]
  have hzmem : z ∈ M.allocSet (S ∪ T) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rcases Finset.mem_union.1 hi with h | h
      · rw [ezS i h]
        exact hzS.1 i h
      · rw [ezT i h]
        exact hzT.1 i h
    · have h1 : i ∉ S := fun h => hi (Finset.mem_union_left _ h)
      have h2 : i ∉ T := fun h => hi (Finset.mem_union_right _ h)
      simp only [hz, h1, ↓reduceIte]
      exact hzT.2.1 i h2
    · rw [Finset.sum_union hST, Finset.sum_union hST, Finset.sum_congr rfl ezS,
        Finset.sum_congr rfl ezT, hzS.2.2, hzT.2.2]
  have hout : M.output (S ∪ T) z = M.output S zS + M.output T zT := by
    unfold TPMarket.output
    rw [Finset.sum_union hST]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [ezS i hi]
    · exact Finset.sum_congr rfl fun i hi => by rw [ezT i hi]
  change M.worth S + M.worth T ≤ M.worth (S ∪ T)
  rw [← hzSv, ← hzTv, ← hout]
  exact hmax z hzmem

/-- **Claim** (O&R, §13.4, p. 264). The game of a market is cohesive (from superadditivity,
`claim_13_1_a`). -/
theorem TPMarket.game_isCohesive {U : Type*} [DecidableEq U] {ℓ : ℕ} (M : TPMarket U ℓ) :
    M.game.IsCohesive :=
  claim_13_1_a (claim_13_4_a_superadditive M)

/-! ### Proposition 264.2 -/

/-- **Proposition 264.2** (O&R, p. 264), the main step: the game of a market is balanced.
With `zˢ` optimal for (264.1) and `z*ᵢ = ∑_{S ∋ i} λ_S zᵢˢ`, `z*` is an allocation and, by
concavity (Jensen's inequality with the weights `λ_S`, `S ∋ i`, which sum to `1`),
`v(N) ≥ ∑ᵢ fᵢ(z*ᵢ) ≥ ∑_S λ_S v(S)`. -/
theorem TPMarket.game_isBalanced {U : Type*} [DecidableEq U] {ℓ : ℕ} (M : TPMarket U ℓ) :
    M.game.IsBalanced := by
  intro lam hlam
  change IsBalancedCollection M.N lam at hlam
  change ∑ S ∈ coalitions M.N, lam S * M.worth S ≤ M.worth M.N
  have hsubC : ∀ S ∈ coalitions M.N, S ⊆ M.N := fun S hS => (mem_coalitions.1 hS).2
  choose! zS hzS hzSv hzSmax using
    fun S (hS : S ∈ coalitions M.N) => claim_13_4_a (M := M) (hsubC S hS)
  have hout0 : ∀ S ∈ coalitions M.N, ∀ i, i ∉ S → zS S i = 0 :=
    fun S hS i hi => (hzS S hS).2.1 i hi
  have hz0 : ∀ S ∈ coalitions M.N, ∀ i k, 0 ≤ zS S i k := by
    intro S hS i k
    by_cases hi : i ∈ S
    · exact (hzS S hS).1 i hi k
    · rw [hout0 S hS i hi]
      exact le_rfl
  set zstar : U → Fin ℓ → ℝ := fun i => ∑ S ∈ coalitions M.N, lam S • zS S i with hzstar
  have hfilt : ∀ i, zstar i =
      ∑ S ∈ (coalitions M.N).filter (fun S => i ∈ S), lam S • zS S i := by
    intro i
    rw [Finset.sum_filter, hzstar]
    refine Finset.sum_congr rfl fun S hS => ?_
    split_ifs with h
    · rfl
    · rw [hout0 S hS i h, smul_zero]
  have hzmem : zstar ∈ M.allocSet M.N := by
    refine ⟨fun i _ => ?_, fun i hi => ?_, ?_⟩
    · rw [market_mem_orthant_iff]
      intro k
      simp only [hzstar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun S hS => mul_nonneg (hlam.1 S hS).1 (hz0 S hS i k)
    · exact Finset.sum_eq_zero fun S hS => by
        rw [hout0 S hS i fun h => hi (hsubC S hS h), smul_zero]
    · calc ∑ i ∈ M.N, zstar i = ∑ S ∈ coalitions M.N, lam S • ∑ i ∈ M.N, zS S i := by
            simp only [hzstar, Finset.smul_sum]
            exact Finset.sum_comm
        _ = ∑ S ∈ coalitions M.N, ∑ i ∈ S, lam S • M.ω i := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [← Finset.sum_subset (hsubC S hS) fun i _ hi => hout0 S hS i hi,
              (hzS S hS).2.2, Finset.smul_sum]
        _ = ∑ i ∈ M.N, (∑ S ∈ (coalitions M.N).filter (fun S => i ∈ S), lam S) • M.ω i := by
            rw [sum_coalitions_swap]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_smul.symm
        _ = ∑ i ∈ M.N, M.ω i :=
            Finset.sum_congr rfl fun i hi => by rw [hlam.2 i hi, one_smul]
  have hjensen : ∀ i ∈ M.N, ∑ S ∈ (coalitions M.N).filter (fun S => i ∈ S),
      lam S * M.f i (zS S i) ≤ M.f i (zstar i) := by
    intro i hi
    rw [hfilt i]
    have := (M.f_concave i hi).le_map_sum (t := (coalitions M.N).filter (fun S => i ∈ S))
      (w := lam) (p := fun S => zS S i)
      (fun S hS => (hlam.1 S (Finset.mem_filter.1 hS).1).1) (hlam.2 i hi)
      (fun S hS => (hzS S (Finset.mem_filter.1 hS).1).1 i (Finset.mem_filter.1 hS).2)
    simpa only [smul_eq_mul] using this
  obtain ⟨-, -, -, hmaxN⟩ := claim_13_4_a (M := M) subset_rfl
  calc ∑ S ∈ coalitions M.N, lam S * M.worth S
      = ∑ S ∈ coalitions M.N, ∑ i ∈ S, lam S * M.f i (zS S i) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← hzSv S hS, TPMarket.output, Finset.mul_sum]
    _ = ∑ i ∈ M.N, ∑ S ∈ (coalitions M.N).filter (fun S => i ∈ S),
          lam S * M.f i (zS S i) := sum_coalitions_swap M.N _
    _ ≤ ∑ i ∈ M.N, M.f i (zstar i) := Finset.sum_le_sum hjensen
    _ ≤ M.worth M.N := hmaxN zstar hzmem

/-- **Proposition 264.2** (O&R, p. 264). Every market with transferable payoff has a nonempty
core (the game is balanced, `TPMarket.game_isBalanced`; then Proposition 262.1). -/
theorem proposition_264_2 {U : Type*} {ℓ : ℕ} (M : TPMarket U ℓ) : M.core.Nonempty := by
  classical
  exact (proposition_262_1 M.game).2 M.game_isBalanced

/-! ### Markets with `ℓ = 2` and `fᵢ(a, b) = min {a, b}` -/

/-- The market with two inputs, endowments `ω` and the production function `min {a, b}` for
every agent (the markets of Example 265.1 and Exercise 265.2). -/
noncomputable def minMarket {U : Type*} (N : Finset U) (ω : U → Fin 2 → ℝ)
    (hω : ∀ i ∈ N, ω i ∈ MWG.ConsumerChoice.nonnegOrthant 2) : TPMarket U 2 where
  N := N
  hℓ := two_pos
  ω := ω
  ω_mem := hω
  f := fun _ z => min (z 0) (z 1)
  f_nonneg := fun _ _ _ hz => le_min (market_mem_orthant_iff.1 hz 0) (market_mem_orthant_iff.1 hz 1)
  f_cont := fun _ _ => ((continuous_apply 0).min (continuous_apply 1)).continuousOn
  f_mono := fun _ _ _ _ _ h => min_le_min (Pi.le_def.1 h 0) (Pi.le_def.1 h 1)
  f_concave := fun _ _ => ⟨MWG.ConsumerChoice.convex_nonnegOrthant 2,
    fun x _ y _ a b ha hb _ => by
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      exact le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hb))
        (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb))⟩

/-- In a `min` market, `v(S) = min {∑_{i ∈ S} ωᵢ₁, ∑_{i ∈ S} ωᵢ₂}`: no allocation does better
(`∑ min ≤ min ∑`), and the equal split of the coalition's endowment attains it. -/
theorem minMarket_worth {U : Type*} {N : Finset U} {ω : U → Fin 2 → ℝ}
    {hω : ∀ i ∈ N, ω i ∈ MWG.ConsumerChoice.nonnegOrthant 2} {S : Finset U} (hS : S ⊆ N) :
    (minMarket N ω hω).worth S = min (∑ i ∈ S, ω i 0) (∑ i ∈ S, ω i 1) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [TPMarket.worth_empty]
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 hne.card_pos
  set W : Fin 2 → ℝ := ∑ j ∈ S, ω j with hW
  have hWk : ∀ k, W k = ∑ j ∈ S, ω j k := fun k => by rw [hW, Finset.sum_apply]
  set z : U → Fin 2 → ℝ := fun i => if i ∈ S then (1 / (S.card : ℝ)) • W else 0 with hz
  have hzS : ∀ i ∈ S, z i = (1 / (S.card : ℝ)) • W := fun i hi => by simp [hz, hi]
  have hzmem : z ∈ (minMarket N ω hω).allocSet S := by
    refine ⟨fun i hi => ?_, fun i hi => by simp [hz, hi], ?_⟩
    · rw [hzS i hi, market_mem_orthant_iff]
      intro k
      rw [Pi.smul_apply, smul_eq_mul, hWk]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj =>
        market_mem_orthant_iff.1 (hω j (hS hj)) k)
    · change ∑ i ∈ S, z i = W
      rw [Finset.sum_congr rfl hzS, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_one_div_cancel hc.ne', one_smul]
  have hout : (minMarket N ω hω).output S z = min (∑ i ∈ S, ω i 0) (∑ i ∈ S, ω i 1) := by
    change ∑ i ∈ S, min (z i 0) (z i 1) = _
    rw [Finset.sum_congr rfl fun i hi => by rw [hzS i hi], Finset.sum_const, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, hWk]
    rw [← mul_min_of_nonneg _ _ (by positivity), ← mul_assoc, mul_one_div_cancel hc.ne',
      one_mul]
  have hub : ∀ z' ∈ (minMarket N ω hω).allocSet S,
      (minMarket N ω hω).output S z' ≤ (minMarket N ω hω).output S z := by
    intro z' hz'
    have hcoord : ∀ k, ∑ i ∈ S, z' i k = ∑ i ∈ S, ω i k := fun k => by
      have := congrFun hz'.2.2 k
      simpa [Finset.sum_apply, minMarket] using this
    rw [hout, ← hcoord 0, ← hcoord 1]
    exact le_min (Finset.sum_le_sum fun i _ => min_le_left _ _)
      (Finset.sum_le_sum fun i _ => min_le_right _ _)
  rw [TPMarket.worth_eq_of_max hzmem hub, hout]

/-! ### Example 265.1 -/

/-- **Example 265.1** (O&R, p. 265). The endowments: `(1, 0)` for the agents in `K`, `(0, 1)`
for the others. -/
noncomputable def example265Endow {U : Type*} [DecidableEq U] (K : Finset U) (i : U) :
    Fin 2 → ℝ :=
  if i ∈ K then ![1, 0] else ![0, 1]

/-- The endowments of Example 265.1 are input vectors. -/
theorem example265Endow_mem {U : Type*} [DecidableEq U] (K : Finset U) (i : U) :
    example265Endow K i ∈ MWG.ConsumerChoice.nonnegOrthant 2 := by
  rw [market_mem_orthant_iff]
  intro k
  unfold example265Endow
  split_ifs <;> fin_cases k <;> simp

/-- **Example 265.1** (O&R, p. 265). The market: `N = K ∪ M`, `ℓ = 2`, `ωᵢ = (1, 0)` for
`i ∈ K`, `ωᵢ = (0, 1)` for `i ∈ M`, and `fᵢ(a, b) = min {a, b}`. -/
noncomputable def example265Market {U : Type*} [DecidableEq U] (K M : Finset U) :
    TPMarket U 2 :=
  minMarket (K ∪ M) (example265Endow K) fun i _ => example265Endow_mem K i

/-- **Example 265.1** (O&R, p. 265). `v(S) = min {|K ∩ S|, |M ∩ S|}` (`K` and `M` disjoint). -/
theorem example_265_1_a {U : Type*} [DecidableEq U] {K M : Finset U} (hKM : Disjoint K M)
    {S : Finset U} (hS : S ⊆ K ∪ M) :
    (example265Market K M).game.v S = min ((K ∩ S).card : ℝ) ((M ∩ S).card : ℝ) := by
  change (minMarket _ _ _).worth S = _
  rw [minMarket_worth hS]
  have e0 : ∀ i, example265Endow K i 0 = if i ∈ K then 1 else 0 := fun i => by
    unfold example265Endow
    split_ifs <;> simp
  have e1 : ∀ i ∈ S, example265Endow K i 1 = if i ∈ M then 1 else 0 := fun i hi => by
    unfold example265Endow
    by_cases hK : i ∈ K
    · have hM : i ∉ M := Finset.disjoint_left.1 hKM hK
      simp [hK, hM]
    · have hM : i ∈ M := (Finset.mem_union.1 (hS hi)).resolve_left hK
      simp [hK, hM]
  rw [Finset.sum_congr rfl fun i _ => e0 i, Finset.sum_congr rfl e1, Finset.sum_boole,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.inter_comm S K, Finset.inter_comm S M]

/-- **Example 265.1** (O&R, p. 265). By Proposition 264.2 the core is nonempty. -/
theorem example_265_1_b {U : Type*} [DecidableEq U] (K M : Finset U) :
    (example265Market K M).core.Nonempty :=
  proposition_264_2 _

/-- Two TU games with the same players and the same worths of all subsets of the players
have the same core. -/
theorem TUGame.core_congr {U : Type*} {G H : TUGame U} (hN : G.N = H.N)
    (hv : ∀ S, S ⊆ G.N → G.v S = H.v S) : G.core = H.core := by
  ext x
  rw [G.mem_core_iff, H.mem_core_iff, ← hN, hv G.N subset_rfl]
  exact and_congr Iff.rfl (forall_congr' fun S => imp_congr_right fun hS => by rw [hv S hS.2])

/-- **Example 265.1** (O&R, p. 265). If `|K| < |M|`, the core consists of the single profile in
which every agent in `K` receives `1` and every agent in `M` receives `0`: the game is the
market for an indivisible good of Example 260.1 with sellers `K` and buyers `M`
(`example_260_1`). -/
theorem example_265_1_c {U : Type*} [DecidableEq U] {K M : Finset U} (hKM : Disjoint K M)
    (hcard : K.card < M.card) :
    (example265Market K M).core = {x | (∀ i ∈ K, x i = 1) ∧ ∀ i ∈ M, x i = 0} := by
  have hcore : (example265Market K M).core = (indivGame M K).core := by
    refine TUGame.core_congr (Finset.union_comm K M) fun S hS => ?_
    rw [example_265_1_a hKM hS]
    change _ = ((min (S ∩ M).card (S ∩ K).card : ℕ) : ℝ)
    rw [Nat.cast_min, min_comm, Finset.inter_comm S M, Finset.inter_comm S K]
  rw [hcore]
  exact example_260_1 hKM.symm hcard

/-! ### Exercise 265.2 -/

/-- **Exercise 265.2** (O&R, p. 265). The endowments (agents `0, …, 4` for the book's
`1, …, 5`): `ω₁ = ω₂ = (2, 0)`, `ω₃ = ω₄ = ω₅ = (0, 1)`. -/
noncomputable def exercise265Endow (i : Fin 5) : Fin 2 → ℝ :=
  if i ∈ ({0, 1} : Finset (Fin 5)) then ![2, 0] else ![0, 1]

/-- **Exercise 265.2** (O&R, p. 265). The market: five agents, `fᵢ(a, b) = min {a, b}`. -/
noncomputable def exercise265Market : TPMarket (Fin 5) 2 :=
  minMarket Finset.univ exercise265Endow fun i _ => by
    rw [market_mem_orthant_iff]
    intro k
    unfold exercise265Endow
    split_ifs <;> fin_cases k <;> simp

/-- **Exercise 265.2(a)** (O&R, p. 265), the coalitional form:
`v(S) = min {2 |S ∩ {1, 2}|, |S ∩ {3, 4, 5}|}`. -/
theorem exercise_265_2_a_worth (S : Finset (Fin 5)) :
    exercise265Market.game.v S =
      ((min (2 * (S ∩ {0, 1}).card) (S \ {0, 1}).card : ℕ) : ℝ) := by
  change (minMarket _ _ _).worth S = _
  rw [minMarket_worth (Finset.subset_univ S)]
  have e0 : ∀ i, exercise265Endow i 0 = 2 * if i ∈ ({0, 1} : Finset (Fin 5)) then 1 else 0 :=
    fun i => by
      unfold exercise265Endow
      split_ifs <;> simp
  have e1 : ∀ i, exercise265Endow i 1 = if i ∉ ({0, 1} : Finset (Fin 5)) then 1 else 0 :=
    fun i => by
      unfold exercise265Endow
      by_cases h : i ∈ ({0, 1} : Finset (Fin 5)) <;> simp [h]
  rw [Finset.sum_congr rfl fun i _ => e0 i, Finset.sum_congr rfl fun i _ => e1 i,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter,
    ← Finset.sdiff_eq_filter]
  push_cast
  rfl

/-- **Exercise 265.2(a)** (O&R, p. 265). The core is the single profile `(0, 0, 1, 1, 1)`.
From the coalitions `{i, j, k}` with `i ∈ {1, 2}`, `j, k ∈ {3, 4, 5}` (worth `2`):
`x₁ ≥ 2x₂` and `x₂ ≥ 2x₁`, so `x₁ = x₂ = 0`, and then the pairs among `3, 4, 5` get `2`. -/
theorem exercise_265_2_a : exercise265Market.core = {![0, 0, 1, 1, 1]} := by
  have hN : exercise265Market.game.N = Finset.univ := rfl
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    have key : ∀ (s : Finset (Fin 5)) (m : ℕ),
        min (2 * (s ∩ {0, 1}).card) (s \ {0, 1}).card = m → (m : ℝ) ≤ ∑ i ∈ s, x i := by
      intro s m hm
      have := TUGame.worth_le_sum_of_mem_core hx (S := s) (by rw [hN]; exact Finset.subset_univ s)
      rwa [exercise_265_2_a_worth, hm] at this
    have heff := ((exercise265Market.game.mem_core_iff x).1 hx).1
    rw [hN, exercise_265_2_a_worth,
      show min (2 * ((Finset.univ : Finset (Fin 5)) ∩ {0, 1}).card)
        ((Finset.univ : Finset (Fin 5)) \ {0, 1}).card = 3 by decide] at heff
    have h0 := key {0} 0 (by decide)
    have h1 := key {1} 0 (by decide)
    have h023 := key {0, 2, 3} 2 (by decide)
    have h024 := key {0, 2, 4} 2 (by decide)
    have h034 := key {0, 3, 4} 2 (by decide)
    have h123 := key {1, 2, 3} 2 (by decide)
    have h124 := key {1, 2, 4} 2 (by decide)
    have h134 := key {1, 3, 4} 2 (by decide)
    simp [Finset.sum_insert, Fin.sum_univ_five] at heff h0 h1 h023 h024 h034 h123 h124 h134
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    have hx : ∀ i : Fin 5, (![0, 0, 1, 1, 1] : Fin 5 → ℝ) i =
        if i ∉ ({0, 1} : Finset (Fin 5)) then 1 else 0 := by
      intro i
      fin_cases i <;> simp
    have hsum : ∀ S : Finset (Fin 5), ∑ i ∈ S, (![0, 0, 1, 1, 1] : Fin 5 → ℝ) i =
        ((S \ {0, 1}).card : ℝ) := fun S => by
      rw [Finset.sum_congr rfl fun i _ => hx i, Finset.sum_boole, ← Finset.sdiff_eq_filter]
    change _ ∈ exercise265Market.game.core
    rw [TUGame.mem_core_iff, hN]
    refine ⟨?_, fun S _ => ?_⟩
    · rw [hsum, exercise_265_2_a_worth]
      exact_mod_cast (by decide : ((Finset.univ : Finset (Fin 5)) \ {0, 1}).card =
        min (2 * ((Finset.univ : Finset (Fin 5)) ∩ {0, 1}).card)
          ((Finset.univ : Finset (Fin 5)) \ {0, 1}).card)
    · rw [hsum, exercise_265_2_a_worth]
      exact_mod_cast min_le_right _ _

/-- **Exercise 265.2(b)** (O&R, p. 265). The agents `3, 4, 5` act as one block: players `0, 1`
(the book's agents `1, 2`) and `2` (the syndicate `{3, 4, 5}`). -/
def syndicateBlocks : Fin 3 → Finset (Fin 5) :=
  ![{0}, {1}, {2, 3, 4}]

/-- **Exercise 265.2(b)** (O&R, p. 265). The three-player game of the syndicate: the worth of a
set of blocks is the worth in the market of the union of its members. -/
noncomputable def syndicateGame : TUGame (Fin 3) where
  N := Finset.univ
  v T := exercise265Market.game.v (T.biUnion syndicateBlocks)
  v_empty := by
    rw [Finset.biUnion_empty]
    exact exercise265Market.game.v_empty

/-- **Exercise 265.2(b)** (O&R, p. 265). The syndicate game: a set of blocks without the
syndicate has worth `0`; with it, `0`, `2` or `3` as it contains none, one or both of the
agents `1, 2` (i.e. `v({1, s}) = v({2, s}) = 2`, `v(N) = 3`, all other worths `0`). -/
theorem syndicateGame_worth (T : Finset (Fin 3)) :
    syndicateGame.v T = ((if 2 ∈ T then (if 0 ∈ T then (if 1 ∈ T then 3 else 2) else
      (if 1 ∈ T then 2 else 0)) else 0 : ℕ) : ℝ) := by
  have hnat : ∀ T : Finset (Fin 3),
      min (2 * ((T.biUnion syndicateBlocks) ∩ {0, 1}).card)
        ((T.biUnion syndicateBlocks) \ {0, 1}).card =
      if 2 ∈ T then (if 0 ∈ T then (if 1 ∈ T then 3 else 2) else
        (if 1 ∈ T then 2 else 0)) else 0 := by decide
  change exercise265Market.game.v _ = _
  rw [exercise_265_2_a_worth, hnat T]

/-- `x(T)` for a profile of the three-player syndicate game. -/
theorem syndicate_sum (x : Fin 3 → ℝ) (T : Finset (Fin 3)) :
    ∑ i ∈ T, x i = (if 0 ∈ T then x 0 else 0) + (if 1 ∈ T then x 1 else 0) +
      (if 2 ∈ T then x 2 else 0) := by
  conv_lhs => rw [← Finset.filter_univ_mem T]
  rw [Finset.sum_filter, Fin.sum_univ_three]

/-- **Exercise 265.2(b)** (O&R, p. 265). The core of the syndicate game:
`x₁, x₂ ∈ [0, 1]` and `x₁ + x₂ + x_s = 3`. -/
theorem exercise_265_2_b_core : syndicateGame.core =
    {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 + x 1 + x 2 = 3} := by
  have hN : syndicateGame.N = Finset.univ := rfl
  ext x
  rw [TUGame.mem_core_iff, hN]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨heff, hS⟩
    have c : ∀ T : Finset (Fin 3), T.Nonempty → syndicateGame.v T ≤ ∑ i ∈ T, x i :=
      fun T hT => hS T ⟨hT, Finset.subset_univ T⟩
    have h0 := c {0} (Finset.singleton_nonempty 0)
    have h1 := c {1} (Finset.singleton_nonempty 1)
    have h02 := c {0, 2} (Finset.insert_nonempty _ _)
    have h12 := c {1, 2} (Finset.insert_nonempty _ _)
    rw [syndicateGame_worth, syndicate_sum] at heff h0 h1 h02 h12
    simp at heff h0 h1 h02 h12
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h0', h1, h1', h3⟩
    refine ⟨?_, fun T _ => ?_⟩
    · rw [syndicateGame_worth, syndicate_sum]
      simp
      linarith
    · rw [syndicateGame_worth, syndicate_sum]
      by_cases a : (0 : Fin 3) ∈ T <;> by_cases b : (1 : Fin 3) ∈ T <;>
        by_cases c : (2 : Fin 3) ∈ T <;> simp [a, b, c] <;> linarith

/-- **Exercise 265.2(b)** (O&R, p. 265). The core does not predict that forming the syndicate
benefits its members: in the core of the syndicate game the syndicate receives between `1` and
`3`, never more than the `3` its members receive together in the core of the market
(`exercise_265_2_a`), and possibly less (e.g. `(1, 1, 1)`). The interpretation is verbal. -/
theorem exercise_265_2_b :
    (∀ x ∈ syndicateGame.core, 1 ≤ x 2 ∧ x 2 ≤ 3) ∧ (∃ x ∈ syndicateGame.core, x 2 < 3) ∧
      ∀ x ∈ exercise265Market.core, x 2 + x 3 + x 4 = 3 := by
  rw [exercise_265_2_b_core, exercise_265_2_a]
  refine ⟨fun x hx => ?_, ⟨![1, 1, 1], ?_, ?_⟩, fun x hx => ?_⟩
  · obtain ⟨h0, h0', h1, h1', h3⟩ := hx
    constructor <;> linarith
  · simp only [Set.mem_ofPred_eq]
    norm_num
  · norm_num
  · rw [Set.mem_singleton_iff.1 hx]
    norm_num

end OR.Core
