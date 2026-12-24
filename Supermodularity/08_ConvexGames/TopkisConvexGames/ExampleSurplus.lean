/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisConvexGames.ExampleTools
import TopkisConvexGames.ParameterGames

/-!
# Example: monotonic surplus sharing

Topkis, *Supermodularity and Complementarity*, Section 5.3.2 (pp. 240-241). Agent `i` receives
`r i` when the agents act independently, and all agents together receive `q` when they cooperate.
The game is `f S = ∑ i ∈ S, r i` for `S ≠ N` and `f N = q` (`surplusGame`).

* `claim_5_3_surplus_convex_iff`: with two or more agents, the game is supermodular exactly when
  `∑ i, r i ≤ q`. With one agent it is always supermodular, so the printed equivalence fails there
  (`claim_5_3_surplus_convex_iff_printed_false`).
* `claim_5_3_surplus_core`: the solutions of the surplus sharing problem are the core.
* `claim_5_3_surplus_greedy`, `claim_5_3_surplus_permutations`, `claim_5_3_surplus_extremePoints`,
  `claim_5_3_surplus_shapley`: the greedy payoffs, the `n` extreme points and the Shapley value.
* `claim_5_3_surplus_complementary`, `claim_5_3_surplus_extreme_monotone`,
  `claim_5_3_surplus_shapley_monotone`, `claim_5_3_surplus_shares`: solutions that increase with a
  parameter.

The results that need only `∑ i, r i ≤ q` are stated with this hypothesis; the book assumes `<`.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The problem and the game -/

omit [DecidableEq ι] in
/-- A solution of the **surplus sharing problem** (Topkis, p. 240): the return `q` is distributed,
and each agent receives at least what it receives on its own. -/
structure IsSurplusSolution (r : ι → ℝ) (q : ℝ) (y : ι → ℝ) : Prop where
  feasible : ∑ i, y i = q
  individual : ∀ i, r i ≤ y i

/-- The **surplus sharing game** (Topkis, p. 240). -/
def surplusGame (r : ι → ℝ) (q : ℝ) (S : Finset ι) : ℝ :=
  if S = Finset.univ then q else ∑ i ∈ S, r i

/-- The game is the sum of an additive game and of the surplus, which only all agents earn. -/
theorem surplusGame_eq (r : ι → ℝ) (q : ℝ) (S : Finset ι) : surplusGame r q S =
    ∑ i ∈ S, r i + (q - ∑ i, r i) * unanimityGame Finset.univ S := by
  rw [surplusGame, unanimityGame]
  by_cases h : S = Finset.univ
  · subst h; simp
  · have h1 : ¬ Finset.univ ⊆ S := fun h2 => h (Finset.univ_subset_iff.1 h2)
    simp [h, h1]

/-- **Topkis, p. 240**: the surplus sharing game is a convex game when the surplus is not
negative. -/
theorem claim_5_3_surplus_convex [Nonempty ι] {r : ι → ℝ} {q : ℝ} (h : ∑ i, r i ≤ q) :
    IsConvexGame (surplusGame r q) := by
  have h1 := unanimityGame_isConvexGame (R := (Finset.univ : Finset ι)) Finset.univ_nonempty
    (sub_nonneg.2 h)
  refine ⟨by rw [surplusGame_eq]; simpa using h1.empty, fun S _ T _ => ?_⟩
  change surplusGame r q S + surplusGame r q T ≤
    surplusGame r q (S ∪ T) + surplusGame r q (S ∩ T)
  have h2 := convexGame_union_inter h1 S T
  have h3 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := r)
  simp only [surplusGame_eq]
  linarith

/-- **Topkis, p. 240**: with two or more agents, the function of the surplus sharing game is
supermodular if and only if `∑ i, r i ≤ q`. -/
theorem claim_5_3_surplus_convex_iff [Nontrivial ι] (r : ι → ℝ) (q : ℝ) :
    SupermodularOn (surplusGame r q) Set.univ ↔ ∑ i, r i ≤ q := by
  refine ⟨fun h => ?_, fun h => (claim_5_3_surplus_convex h).supermodular⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have h1 := h (Set.mem_univ ({i} : Finset ι)) (Set.mem_univ (Finset.univ.erase i))
  change surplusGame r q {i} + surplusGame r q (Finset.univ.erase i) ≤
    surplusGame r q ({i} ∪ Finset.univ.erase i) + surplusGame r q ({i} ∩ Finset.univ.erase i) at h1
  have e1 : ({i} : Finset ι) ∪ Finset.univ.erase i = Finset.univ := by
    ext k; by_cases hk : k = i <;> simp [hk]
  have e2 : ({i} : Finset ι) ∩ Finset.univ.erase i = ∅ := by
    ext k; by_cases hk : k = i <;> simp [hk]
  have n1 : ({i} : Finset ι) ≠ Finset.univ := fun h2 =>
    hij (Finset.mem_singleton.1 (h2 ▸ Finset.mem_univ j)).symm
  have n2 : Finset.univ.erase i ≠ Finset.univ := fun h2 =>
    Finset.notMem_erase i _ (h2 ▸ Finset.mem_univ i)
  have n3 : (∅ : Finset ι) ≠ Finset.univ := fun h2 =>
    Finset.notMem_empty i (h2 ▸ Finset.mem_univ i)
  rw [e1, e2] at h1
  simp only [surplusGame, n1, n2, n3, ↓reduceIte, Finset.sum_singleton, Finset.sum_empty,
    add_zero] at h1
  rwa [Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1

/-- With one agent the function of the surplus sharing game is always supermodular. -/
theorem claim_5_3_surplus_one_agent [Subsingleton ι] (r : ι → ℝ) (q : ℝ) :
    SupermodularOn (surplusGame r q) Set.univ := by
  rw [supermodularOn_finset_iff_pair]
  exact fun _ i j hij => absurd (Subsingleton.elim i j) hij

/-- **Topkis, p. 240**, as printed: for every number of agents the function of the surplus sharing
game would be supermodular only if `∑ i, r i ≤ q`. This is false for one agent. -/
theorem claim_5_3_surplus_convex_iff_printed_false :
    ¬ ∀ (r : Fin 1 → ℝ) (q : ℝ), SupermodularOn (surplusGame r q) Set.univ ↔ ∑ i, r i ≤ q := by
  intro h
  have := (h 1 0).1 (claim_5_3_surplus_one_agent 1 0)
  norm_num at this

/-- **Topkis, p. 240**: the solutions of the surplus sharing problem are the vectors in the core of
the surplus sharing game. -/
theorem claim_5_3_surplus_core {r : ι → ℝ} {q : ℝ} (h : ∑ i, r i ≤ q) (y : ι → ℝ) :
    IsSurplusSolution r q y ↔ y ∈ core (surplusGame r q) := by
  rw [mem_core]
  constructor
  · intro hy
    refine ⟨by rw [hy.feasible, surplusGame, ite_eq_left rfl], fun S => ?_⟩
    by_cases hS : S = Finset.univ
    · subst hS
      rw [hy.feasible, surplusGame, ite_eq_left rfl]
    · rw [surplusGame, ite_eq_right hS]
      exact Finset.sum_le_sum fun i _ => hy.individual i
  · rintro ⟨h1, h2⟩
    rw [surplusGame, ite_eq_left rfl] at h1
    refine ⟨h1, fun i => ?_⟩
    have h3 := h2 {i}
    by_cases hi : ({i} : Finset ι) = Finset.univ
    · rw [surplusGame, ite_eq_left hi, Finset.sum_singleton] at h3
      rw [← hi, Finset.sum_singleton] at h
      exact h.trans h3
    · rwa [surplusGame, ite_eq_right hi, Finset.sum_singleton, Finset.sum_singleton] at h3

/-! ### Greedy payoffs and extreme points -/

/-- The solution in which agent `m` receives the whole surplus. -/
def surplusTo (r : ι → ℝ) (q : ℝ) (m i : ι) : ℝ :=
  if i = m then q - ∑ k ∈ Finset.univ.erase m, r k else r i

/-- Agent `m` receives its own return and the surplus. -/
theorem surplusTo_eq (r : ι → ℝ) (q : ℝ) (m i : ι) : surplusTo r q m i =
    r i + (if i = m then 1 else 0) * (q - ∑ k, r k) := by
  rw [surplusTo]
  by_cases h : i = m
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  · simp [h]

omit [DecidableEq ι] in
/-- The last agent `π(n)` of a permutation. -/
def lastPlayer [Nonempty ι] (π : Fin (Fintype.card ι) ≃ ι) : ι :=
  π ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩

/-- **Topkis, p. 240**: the greedy algorithm for the permutation `π` gives `r i` to each agent
`i ≠ π(n)`, and `q - ∑ k ≠ π(n), r k` to agent `π(n)`. -/
theorem claim_5_3_surplus_greedy [Nonempty ι] (r : ι → ℝ) (q : ℝ)
    (π : Fin (Fintype.card ι) ≃ ι) :
    greedy (surplusGame r q) π = surplusTo r q (lastPlayer π) ∧
      (∀ i, i ≠ lastPlayer π → greedy (surplusGame r q) π i = r i) ∧
        greedy (surplusGame r q) π (lastPlayer π) =
          q - ∑ k ∈ Finset.univ.erase (lastPlayer π), r k := by
  have key : greedy (surplusGame r q) π = surplusTo r q (lastPlayer π) := by
    funext i
    have hlt := (π.symm i).2
    have h1 := notMem_ahead π (π.symm i)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : (insert i (ahead π (π.symm i)) = Finset.univ) ↔ i = lastPlayer π := by
      have h3 := ahead_succ π (π.symm i)
      rw [Equiv.apply_symm_apply] at h3
      rw [← h3, lastPlayer, ← Equiv.symm_apply_eq, Fin.ext_iff, ← Finset.card_eq_iff_eq_univ,
        card_ahead π hlt]
      simp only
      omega
    rw [greedy_eq_marginal, surplusGame_eq, surplusGame_eq, Finset.sum_insert h1, surplusTo_eq]
    simp only [unanimityGame, Finset.univ_subset_iff, h2]
    have h4 : ahead π (π.symm i) ≠ Finset.univ := fun h => h1 (h ▸ Finset.mem_univ i)
    rw [ite_eq_right h4]
    ring
  refine ⟨key, fun i hi => ?_, ?_⟩
  · rw [key, surplusTo, ite_eq_right hi]
  · rw [key, surplusTo, ite_eq_left rfl]

/-- **Topkis, p. 240**: `(n - 1)!` permutations have the same last agent, and the greedy payoff
vectors of these permutations are identical. -/
theorem claim_5_3_surplus_permutations [Nonempty ι] (r : ι → ℝ) (q : ℝ) (m : ι) :
    (Finset.univ.filter fun π : Fin (Fintype.card ι) ≃ ι => lastPlayer π = m).card =
      (Fintype.card ι - 1).factorial ∧
      ∀ π : Fin (Fintype.card ι) ≃ ι, lastPlayer π = m →
        greedy (surplusGame r q) π = surplusTo r q m := by
  refine ⟨?_, fun π hπ => by rw [(claim_5_3_surplus_greedy r q π).1, hπ]⟩
  have h1 : ∀ m' : ι,
      (Finset.univ.filter fun π : Fin (Fintype.card ι) ≃ ι => lastPlayer π = m').card =
        (Finset.univ.filter fun π : Fin (Fintype.card ι) ≃ ι => lastPlayer π = m).card := by
    intro m'
    refine Finset.card_bij' (fun π _ => π.trans (Equiv.swap m' m))
      (fun π _ => π.trans (Equiv.swap m' m)) ?_ ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hπ' : π _ = _ := hπ.2
      change π.trans (Equiv.swap m' m) _ = _
      rw [Equiv.trans_apply, hπ', Equiv.swap_apply_left]
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hπ' : π _ = _ := hπ.2
      change π.trans (Equiv.swap m' m) _ = _
      rw [Equiv.trans_apply, hπ', Equiv.swap_apply_right]
    · intro π _; ext; simp
    · intro π _; ext; simp
  have h2 := Finset.card_eq_sum_card_fiberwise (f := fun π : Fin (Fintype.card ι) ≃ ι =>
    lastPlayer π) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_coe.2
      (Finset.mem_univ _)
  rw [Finset.sum_congr rfl fun m' _ => h1 m', Finset.sum_const, Finset.card_univ,
    claim_5_1_card_permutations, Finset.card_univ, smul_eq_mul,
    ← Nat.mul_factorial_pred Fintype.card_ne_zero] at h2
  exact (Nat.eq_of_mul_eq_mul_left Fintype.card_pos h2).symm

omit [DecidableEq ι] in
/-- Every agent is the last agent of some permutation. -/
theorem exists_lastPlayer_eq [Nonempty ι] (m : ι) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, lastPlayer π = m := by
  classical
  have h := (claim_5_3_surplus_permutations (0 : ι → ℝ) 0 m).1
  obtain ⟨π, hπ⟩ := Finset.card_pos.1 (h ▸ Nat.factorial_pos _)
  exact ⟨π, (Finset.mem_filter.1 hπ).2⟩

/-- With a positive surplus, different agents who receive it give different solutions. -/
theorem surplusTo_injective {r : ι → ℝ} {q : ℝ} (h : ∑ i, r i < q) :
    Function.Injective (surplusTo r q) := by
  intro m m' hm
  by_contra hne
  have h1 := congrFun hm m
  rw [surplusTo_eq, surplusTo_eq, ite_eq_left rfl, ite_eq_right hne] at h1
  linarith

/-- **Topkis, p. 240**: the extreme points of the set of solutions of the surplus sharing problem,
which is the core, are the greedy payoff vectors. These are the `n` vectors in which one agent
receives the whole surplus, and they are distinct when the surplus is positive. -/
theorem claim_5_3_surplus_extremePoints [Nonempty ι] {r : ι → ℝ} {q : ℝ} (h : ∑ i, r i < q) :
    (core (surplusGame r q)).extremePoints ℝ = Set.range (surplusTo r q) ∧
      {y | IsSurplusSolution r q y}.extremePoints ℝ = Set.range (surplusTo r q) ∧
        (Set.range (surplusTo r q)).ncard = Fintype.card ι := by
  have h1 : (core (surplusGame r q)).extremePoints ℝ = Set.range (surplusTo r q) := by
    rw [theorem_5_2_4_a (claim_5_3_surplus_convex h.le)]
    ext y
    constructor
    · rintro ⟨π, rfl⟩
      exact ⟨lastPlayer π, (claim_5_3_surplus_greedy r q π).1.symm⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨π, hπ⟩ := exists_lastPlayer_eq m
      exact ⟨π, (claim_5_3_surplus_permutations r q m).2 π hπ⟩
  refine ⟨h1, ?_, ?_⟩
  · rw [← h1]
    congr 1
    ext y
    exact claim_5_3_surplus_core h.le y
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ (surplusTo_injective h),
      Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **Topkis, p. 240**: the Shapley value gives agent `i` the amount
`((n - 1) / n) r i + (1 / n) (q - ∑ k ≠ i, r k)`, which is `r i` plus an equal share of the
surplus. -/
theorem claim_5_3_surplus_shapley [Nonempty ι] (r : ι → ℝ) (q : ℝ) (i : ι) :
    shapley (surplusGame r q) i = r i + 1 / (Fintype.card ι : ℝ) * (q - ∑ k, r k) ∧
      shapley (surplusGame r q) i =
        ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * r i +
          1 / (Fintype.card ι : ℝ) * (q - ∑ k ∈ Finset.univ.erase i, r k) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : shapley (surplusGame r q) i =
      r i + 1 / (Fintype.card ι : ℝ) * (q - ∑ k, r k) := by
    have e : surplusGame r q = fun S =>
        ∑ i ∈ S, r i + (q - ∑ i, r i) * unanimityGame Finset.univ S :=
      funext (surplusGame_eq r q)
    rw [e, shapley_add_games, shapley_additive, shapley_unanimity Finset.univ_nonempty,
      ite_eq_left (Finset.mem_univ i), Finset.card_univ]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  field_simp
  ring

/-! ### Shares of the surplus -/

/-- The distribution in which agent `i` receives `r i` and the fraction `α i` of the surplus
(Topkis, p. 241). -/
def surplusShare (α r : ι → ℝ) (q : ℝ) (i : ι) : ℝ :=
  r i + α i * (q - ∑ k, r k)

/-- The second form of the distribution (Topkis, p. 241). -/
theorem claim_5_3_surplusShare_eq (α r : ι → ℝ) (q : ℝ) (i : ι) : surplusShare α r q i =
    (1 - α i) * r i + α i * (q - ∑ k ∈ Finset.univ.erase i, r k) := by
  rw [surplusShare, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

omit [DecidableEq ι] in
/-- The solutions of the surplus sharing problem are the distributions with nonnegative fractions
`α` that add up to `1`. -/
theorem claim_5_3_surplusShare_iff {r : ι → ℝ} {q : ℝ} (h : ∑ i, r i < q) (y : ι → ℝ) :
    IsSurplusSolution r q y ↔
      ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ y = surplusShare α r q := by
  have hs : 0 < q - ∑ i, r i := sub_pos.2 h
  constructor
  · intro hy
    refine ⟨fun i => (y i - r i) / (q - ∑ k, r k),
      fun i => div_nonneg (sub_nonneg.2 (hy.individual i)) hs.le, ?_, funext fun i => ?_⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, hy.feasible, div_self hs.ne']
    · rw [surplusShare, div_mul_cancel₀ _ hs.ne']
      ring
  · rintro ⟨α, h0, h1, rfl⟩
    refine ⟨?_, fun i => le_add_of_nonneg_right (mul_nonneg (h0 i) hs.le)⟩
    simp only [surplusShare, Finset.sum_add_distrib, ← Finset.sum_mul, h1]
    ring

/-- The extreme points and the Shapley value are special cases of the distribution by fractions
(Topkis, p. 241). -/
theorem claim_5_3_surplusShare_special [Nonempty ι] (r : ι → ℝ) (q : ℝ) :
    (∀ m, surplusTo r q m = surplusShare (fun i => if i = m then 1 else 0) r q) ∧
      shapley (surplusGame r q) = surplusShare (fun _ => 1 / (Fintype.card ι : ℝ)) r q :=
  ⟨fun m => funext fun i => surplusTo_eq r q m i,
    funext fun i => (claim_5_3_surplus_shapley r q i).1⟩

/-! ### Dependence on a parameter -/

variable {T : Type*} [Preorder T]

omit [DecidableEq ι] in
/-- A solution of the **monotonic surplus sharing problem** (Topkis, p. 240): a solution for each
parameter, increasing with the parameter. -/
structure IsMonotonicSurplusSolution (r : T → ι → ℝ) (q : T → ℝ) (y : T → ι → ℝ) : Prop where
  solution : ∀ t, IsSurplusSolution (r t) (q t) (y t)
  monotone : Monotone y

/-- The assumptions on the parameter (Topkis, p. 241): the surplus is positive, and `r t i` and
`q t - ∑ k ≠ i, r t k` increase with `t` for each agent `i`. -/
structure IsMonotonicSurplusData (r : T → ι → ℝ) (q : T → ℝ) : Prop where
  surplus : ∀ t, ∑ i, r t i < q t
  return_mono : ∀ i, Monotone fun t => r t i
  residual_mono : ∀ i, Monotone fun t => q t - ∑ k ∈ Finset.univ.erase i, r t k

/-- An instance: two agents with `r t = (t, 2 t)` and `q t = 1 + 4 t`. -/
theorem monotonicSurplusData_instance : IsMonotonicSurplusData
    (fun (t : ℕ) (i : Fin 2) => ((i : ℕ) + 1 : ℝ) * t) fun t => 1 + 4 * (t : ℝ) := by
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine ⟨fun t => ?_, fun i s t hst => ?_, fun i s t hst => ?_⟩
  · have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    simp [Fin.sum_univ_two]
    linarith
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hst) (by positivity)
  · have h1 : (s : ℝ) ≤ t := Nat.cast_le.2 hst
    fin_cases i
    · simp [e0]; linarith
    · simp [e1]; linarith

/-- The conditions on the parameter imply that it is a complementary parameter for the surplus
sharing games (Topkis, p. 241). -/
theorem claim_5_3_surplus_complementary {r : T → ι → ℝ} {q : T → ℝ}
    (h1 : ∀ i, Monotone fun t => r t i)
    (h2 : ∀ i, Monotone fun t => q t - ∑ k ∈ Finset.univ.erase i, r t k) :
    IsComplementaryParameter fun t => surplusGame (r t) (q t) := by
  rw [claim_5_2_complementary_marginal_iff]
  intro S i hi s t hst
  have hS : S ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ i)
  by_cases hu : insert i S = Finset.univ
  · have hS' : S = Finset.univ.erase i := by rw [← hu, Finset.erase_insert hi]
    have := h2 i hst
    simp only [surplusGame, hu, hS, ↓reduceIte] at this ⊢
    rwa [hS']
  · have := h1 i hst
    simp only [surplusGame, hu, hS, ↓reduceIte, Finset.sum_insert hi] at this ⊢
    linarith

/-- **Topkis, p. 241**: with two or more agents, the conditions on the parameter are equivalent to
the parameter being complementary for the surplus sharing games. -/
theorem claim_5_3_surplus_complementary_iff [Nontrivial ι] (r : T → ι → ℝ) (q : T → ℝ) :
    (IsComplementaryParameter fun t => surplusGame (r t) (q t)) ↔
      (∀ i, Monotone fun t => r t i) ∧
        ∀ i, Monotone fun t => q t - ∑ k ∈ Finset.univ.erase i, r t k := by
  refine ⟨fun h => ?_, fun h => claim_5_3_surplus_complementary h.1 h.2⟩
  rw [claim_5_2_complementary_marginal_iff] at h
  constructor
  · intro i s t hst
    obtain ⟨j, hj⟩ := exists_ne i
    have n1 : insert i (∅ : Finset ι) ≠ Finset.univ := fun h2 => by
      have := h2 ▸ Finset.mem_univ j
      simp [hj] at this
    have n2 : (∅ : Finset ι) ≠ Finset.univ := fun h2 =>
      Finset.notMem_empty i (h2 ▸ Finset.mem_univ i)
    have h1 := h ∅ i (Finset.notMem_empty i) hst
    simpa [surplusGame, n1, n2] using h1
  · intro i s t hst
    have n1 : Finset.univ.erase i ≠ Finset.univ := fun h2 =>
      Finset.notMem_erase i _ (h2 ▸ Finset.mem_univ i)
    have h1 := h _ i (Finset.notMem_erase i Finset.univ) hst
    simpa only [surplusGame, Finset.insert_erase (Finset.mem_univ i), n1, ↓reduceIte] using h1

/-- With one agent the parameter is complementary when `q` increases, whatever `r` is. So the
conditions on p. 241 are not necessary in that case. -/
theorem claim_5_3_surplus_complementary_one_agent (r : T → Fin 1 → ℝ) (q : T → ℝ) :
    (IsComplementaryParameter fun t => surplusGame (r t) (q t)) ↔ Monotone q := by
  rw [claim_5_2_complementary_marginal_iff]
  have n1 : ∀ i : Fin 1, insert i (∅ : Finset (Fin 1)) = Finset.univ := by decide
  have n2 : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  constructor
  · intro h
    have h1 := h ∅ 0 (Finset.notMem_empty 0)
    simpa [surplusGame, n1, n2] using h1
  · intro h S i hi
    have hS : S = ∅ := by
      ext k
      rw [Subsingleton.elim k i]
      simp [hi]
    subst hS
    simpa [surplusGame, n1, n2] using h

/-- **Topkis, p. 241**: for each agent `m`, the extreme point in which `m` receives the surplus,
that is the greedy payoff vector of each permutation with `π(n) = m`, is a solution of the monotonic
surplus sharing problem. -/
theorem claim_5_3_surplus_extreme_monotone [Nonempty ι] {r : T → ι → ℝ} {q : T → ℝ}
    (h : IsMonotonicSurplusData r q) (π : Fin (Fintype.card ι) ≃ ι) :
    IsMonotonicSurplusSolution r q (fun t => greedy (surplusGame (r t) (q t)) π) ∧
      IsMonotonicSurplusSolution r q fun t => surplusTo (r t) (q t) (lastPlayer π) := by
  have h1 : IsMonotonicSurplusSolution r q (fun t => greedy (surplusGame (r t) (q t)) π) :=
    ⟨fun t => (claim_5_3_surplus_core (h.surplus t).le _).2
      (theorem_5_2_1_a (claim_5_3_surplus_convex (h.surplus t).le) π),
      theorem_5_2_7_a (claim_5_3_surplus_complementary h.return_mono h.residual_mono) π⟩
  refine ⟨h1, ?_⟩
  simpa only [(claim_5_3_surplus_greedy _ _ π).1] using h1

/-- **Topkis, p. 241**: the Shapley value is a solution of the monotonic surplus sharing
problem. -/
theorem claim_5_3_surplus_shapley_monotone [Nonempty ι] {r : T → ι → ℝ} {q : T → ℝ}
    (h : IsMonotonicSurplusData r q) :
    IsMonotonicSurplusSolution r q fun t => shapley (surplusGame (r t) (q t)) :=
  ⟨fun t => (claim_5_3_surplus_core (h.surplus t).le _).2
    (theorem_5_2_1_c (claim_5_3_surplus_convex (h.surplus t).le)),
    theorem_5_2_7_b (claim_5_3_surplus_complementary h.return_mono h.residual_mono)⟩

/-- **Topkis, p. 241**: for fixed fractions `α ≥ 0` with sum `1`, giving agent `i` its own return
and the fraction `α i` of the surplus solves the monotonic surplus sharing problem. -/
theorem claim_5_3_surplus_shares {r : T → ι → ℝ} {q : T → ℝ}
    (h : IsMonotonicSurplusData r q) {α : ι → ℝ} (h0 : ∀ i, 0 ≤ α i) (h1 : ∑ i, α i = 1) :
    IsMonotonicSurplusSolution r q fun t => surplusShare α (r t) (q t) := by
  refine ⟨fun t => (claim_5_3_surplusShare_iff (h.surplus t) _).2 ⟨α, h0, h1, rfl⟩,
    fun s t hst i => ?_⟩
  have h2 : α i ≤ 1 := h1 ▸ Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ i)
  simp only [claim_5_3_surplusShare_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.return_mono i hst) (sub_nonneg.2 h2))
    (mul_le_mul_of_nonneg_left (h.residual_mono i hst) (h0 i))

end Topkis.ConvexGames
