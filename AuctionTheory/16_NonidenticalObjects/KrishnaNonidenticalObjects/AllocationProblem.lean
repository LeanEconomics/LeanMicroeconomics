/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaNonidenticalObjects.Substitutes
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The allocation problem

Krishna, *Auction Theory*, §16.5, pp. 233-235.

* `IsLPFeasible`, `IsIPFeasible`: the constraints (16.12) and (16.13) for real and for `0`-`1`
  variables; `objective` is (16.11).
* `equation_16_11`: the maximal value of the integer program is `W(x)`. The program allows unsold
  objects, whereas allocations give everything away. Monotone values reconcile the two.
* `claim_16_additive_alloc`: with additive values each object is allocated independently.
* `claim_16_identical_alloc`: with identical objects only the numbers of units matter.

That the allocation problem is NP-hard is a citation and is not formalised.
-/

namespace Krishna.NonidenticalObjects

variable {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K]

/-- The constraints of the linear relaxation: nonnegative variables, (16.12), so that a buyer is
allocated at most one package, and (16.13), so that an object is allocated at most once. -/
structure IsLPFeasible (θ : ι → Finset K → ℝ) : Prop where
  nonneg : ∀ i S, 0 ≤ θ i S
  buyer : ∀ i, ∑ S, θ i S ≤ 1
  object : ∀ a : K, ∑ S with a ∈ S, ∑ i, θ i S ≤ 1

/-- The constraints of the integer program (Krishna, p. 234): `θⁱ(S) ∈ {0, 1}`, (16.12) and
(16.13). -/
def IsIPFeasible (θ : ι → Finset K → ℝ) : Prop :=
  IsLPFeasible θ ∧ ∀ i S, θ i S = 0 ∨ θ i S = 1

/-- **(16.11)** (Krishna, p. 234): the objective function `∑ᵢ ∑_S xⁱ(S) θⁱ(S)`. -/
def objective (x : ι → PackageValue K) (θ : ι → Finset K → ℝ) : ℝ := ∑ i, ∑ S, x i S * θ i S

/-- Two packages with a common object, for different buyers, have total weight at most one. -/
theorem pair_le_one {θ : ι → Finset K → ℝ} (h0 : ∀ i S, 0 ≤ θ i S)
    (hob : ∀ a : K, ∑ S with a ∈ S, ∑ i, θ i S ≤ 1) {i j : ι} (hij : i ≠ j) {S T : Finset K}
    {a : K} (hS : a ∈ S) (hT : a ∈ T) : θ i S + θ j T ≤ 1 := by
  classical
  refine le_trans ?_ (hob a)
  rw [← Finset.sum_product']
  have hne : (S, i) ≠ (T, j) := fun h => hij (Prod.ext_iff.1 h).2
  rw [← Finset.sum_pair (f := fun p : Finset K × ι => θ p.2 p.1) hne]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => h0 _ _
  intro p hp
  rcases Finset.mem_insert.1 hp with rfl | hp
  · simp [hS]
  · rw [Finset.mem_singleton.1 hp]; simp [hT]

/-- The variables that describe an allocation: `θⁱ(S) = 1` iff `S` is allocated to buyer `i`. -/
def allocVar (A : ι → Finset K) : ι → Finset K → ℝ := fun i S => if A i = S then 1 else 0

omit [Fintype ι] [Fintype K] in
/-- `θⁱ(S) = 1` means that the package `S` is allocated to buyer `i` (Krishna, p. 234). -/
theorem allocVar_eq_one (A : ι → Finset K) (i : ι) (S : Finset K) :
    allocVar A i S = 1 ↔ A i = S := by
  by_cases h : A i = S <;> simp [allocVar, h]

/-- An allocation satisfies the constraints of the integer program, and the objective function is
its welfare. -/
theorem allocVar_feasible (x : ι → PackageValue K) (A : Allocation ι K) :
    IsIPFeasible (allocVar A.1) ∧ objective x (allocVar A.1) = welfare x A.1 := by
  classical
  refine ⟨⟨⟨fun i S => ?_, fun i => ?_, fun a => ?_⟩, fun i S => ?_⟩, ?_⟩
  · by_cases h : A.1 i = S <;> simp [allocVar, h]
  · simp [allocVar]
  · rw [Finset.sum_comm]
    simp only [allocVar, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_alloc_iff]
    simp
  · by_cases h : A.1 i = S <;> simp [allocVar, h]
  · simp [objective, allocVar, welfare]

/-- **The allocation problem** (Krishna, (16.11)-(16.13), p. 234): the maximal value of the integer
program is `W(x)`. -/
theorem equation_16_11 [Nonempty ι] {x : ι → PackageValue K} (hx : ∀ i, IsPackageValue (x i)) :
    IsGreatest {w | ∃ θ, IsIPFeasible θ ∧ objective x θ = w} (maxWelfare x) := by
  classical
  constructor
  · obtain ⟨A, hA⟩ := exists_efficient x
    obtain ⟨h1, h2⟩ := allocVar_feasible x A
    exact ⟨_, h1, h2.trans (equation_16_2 hA).symm⟩
  · rintro w ⟨θ, ⟨hθ, h01⟩, rfl⟩
    -- the package with `θⁱ(S) = 1`, or `∅` if there is none
    let T : ι → Finset K := fun i => if h : ∃ S, θ i S = 1 then h.choose else ∅
    have hT1 : ∀ i S, θ i S = 1 → T i = S := by
      intro i S hS
      have h : ∃ S, θ i S = 1 := ⟨S, hS⟩
      have hTi : T i = h.choose := by simp only [T, h, ↓reduceDIte]
      rw [hTi]
      by_contra hne
      have h2 : θ i h.choose + θ i S ≤ ∑ R, θ i R := by
        rw [← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun R _ _ => hθ.nonneg i R
      have := hθ.buyer i
      rw [h.choose_spec, hS] at h2
      linarith
    have hmem : ∀ i a, a ∈ T i → θ i (T i) = 1 := by
      intro i a ha
      by_cases h : ∃ S, θ i S = 1
      · obtain ⟨S, hS⟩ := h
        rw [hT1 i S hS]; exact hS
      · simp [T, h] at ha
    have hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
      intro i j hij
      refine Finset.disjoint_left.2 fun a hi hj => ?_
      have := pair_le_one hθ.nonneg hθ.object hij hi hj
      rw [hmem i a hi, hmem j a hj] at this
      norm_num at this
    refine le_trans (le_of_eq ?_) (sum_le_maxWelfare hx hdisj)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ∃ S, θ i S = 1
    · obtain ⟨S, hS⟩ := h
      rw [hT1 i S hS, Finset.sum_eq_single S]
      · rw [hS, mul_one]
      · intro R _ hR
        rcases h01 i R with h0 | h1
        · rw [h0, mul_zero]
        · exact absurd ((hT1 i R h1).symm.trans (hT1 i S hS)) hR
      · simp
    · have hTi : T i = ∅ := by simp only [T, h, ↓reduceDIte]
      rw [hTi, (hx i).empty]
      refine Finset.sum_eq_zero fun S _ => ?_
      rcases h01 i S with h0 | h1
      · rw [h0, mul_zero]
      · exact absurd ⟨S, h1⟩ h

omit [DecidableEq K] in
/-- **Claim** (Krishna, pp. 233-234): a value vector has `2 ^ |K|` components, and the integer
program has `N * 2 ^ |K|` variables. -/
theorem claim_16_size :
    Fintype.card (Finset K) = 2 ^ Fintype.card K ∧
      Fintype.card (ι × Finset K) = Fintype.card ι * 2 ^ Fintype.card K := by
  simp [Fintype.card_prod]

/-! ### Two simple cases -/

/-- With additive values, welfare is the sum over the objects of the value to the buyer who
receives the object. -/
theorem welfare_additive {x : ι → PackageValue K} (hx : ∀ i, IsAdditive (x i))
    (A : Allocation ι K) : welfare x A.1 = ∑ a, x (owner A a) {a} := by
  classical
  rw [welfare, ← Finset.sum_fiberwise Finset.univ (owner A)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx i]
  have : A.1 i = Finset.univ.filter fun a => owner A a = i := by
    ext a; simp [mem_alloc_iff]
  rw [this]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

/-- **Claim** (Krishna, p. 235): with additive values the objects are allocated independently: an
allocation is efficient iff every object goes to a buyer with the highest value for it. The maximal
welfare is the sum of the highest values. -/
theorem claim_16_additive_alloc {x : ι → PackageValue K} (hx : ∀ i, IsAdditive (x i))
    (A : Allocation ι K) :
    (IsEfficient x A ↔ ∀ a i, x i {a} ≤ x (owner A a) {a}) ∧
      (IsEfficient x A → maxWelfare x = ∑ a, ⨆ i, x i {a}) := by
  classical
  have key : IsEfficient x A ↔ ∀ a i, x i {a} ≤ x (owner A a) {a} := by
    constructor
    · intro h a i
      let B : Allocation ι K := ofAssign (Function.update (owner A) a i)
      have hB : ∀ c, owner B c = Function.update (owner A) a i c := fun c =>
        (mem_alloc_iff B _ c).1 (by simp [B])
      have h1 := h B
      rw [welfare_additive hx, welfare_additive hx,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
      have h2 : ∑ c ∈ Finset.univ.erase a, x (owner B c) {c} =
          ∑ c ∈ Finset.univ.erase a, x (owner A c) {c} :=
        Finset.sum_congr rfl fun c hc => by
          rw [hB, Function.update_of_ne (Finset.ne_of_mem_erase hc)]
      rw [h2, hB, Function.update_self] at h1
      linarith
    · intro h B
      rw [welfare_additive hx, welfare_additive hx]
      exact Finset.sum_le_sum fun a _ => h a _
  refine ⟨key, fun h => ?_⟩
  rw [equation_16_2 h, welfare_additive hx]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : Nonempty ι := ⟨owner A a⟩
  exact le_antisymm (le_ciSup (f := fun i => x i {a}) (Set.finite_range _).bddAbove (owner A a))
    (ciSup_le fun i => key.1 h a i)

/-- **Claim** (Krishna, p. 235): if the objects are identical, so that buyer `i` values `k` units at
`f i k`, then finding an efficient allocation reduces to choosing the numbers `kᵢ` of units with
`∑ kᵢ = |K|`. -/
theorem claim_16_identical_alloc [Nonempty ι] (f : ι → ℕ → ℝ) :
    IsGreatest {w | ∃ k : ι → ℕ, ∑ i, k i = Fintype.card K ∧ ∑ i, f i (k i) = w}
      (maxWelfare fun i (S : Finset K) => f i S.card) := by
  classical
  constructor
  · obtain ⟨A, hA⟩ := exists_efficient fun i (S : Finset K) => f i S.card
    refine ⟨fun i => (A.1 i).card, ?_, (equation_16_2 hA).symm⟩
    rw [← Finset.card_biUnion fun i _ j _ hij => A.2.disj i j hij, A.2.cover, Finset.card_univ]
  · rintro w ⟨k, hk, rfl⟩
    have hcard : Fintype.card K = Fintype.card (Σ i, Fin (k i)) := by simp [hk]
    let e : K ≃ Σ i, Fin (k i) := Fintype.equivOfCardEq hcard
    have hA : ∀ i, ((ofAssign fun a => (e a).1 : Allocation ι K).1 i).card = k i := by
      intro i
      have h1 : ((ofAssign fun a => (e a).1 : Allocation ι K).1 i).map e.toEmbedding =
          Finset.univ.map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
        ext ⟨j, m⟩
        simp only [mem_ofAssign, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Sigma.mk.injEq]
        constructor
        · rintro ⟨a, h1, h2⟩
          have hij : j = i := by
            have h3 : (e a).1 = j := congrArg Sigma.fst h2
            exact h3.symm.trans h1
          subst hij; exact ⟨m, rfl, HEq.rfl⟩
        · rintro ⟨m', h, -⟩
          exact ⟨e.symm ⟨j, m⟩, by simp [h], e.apply_symm_apply _⟩
      have := congrArg Finset.card h1
      simpa using this
    have := welfare_le_max (fun i (S : Finset K) => f i S.card)
      (ofAssign fun a => (e a).1 : Allocation ι K)
    simpa only [welfare, hA] using this

end Krishna.NonidenticalObjects
