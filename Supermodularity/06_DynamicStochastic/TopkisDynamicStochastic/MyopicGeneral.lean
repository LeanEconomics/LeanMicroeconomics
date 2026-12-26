/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.InducedOrder
import TopkisComparativeStatics.IncreasingSelections

/-!
# Myopic decisions (Topkis, Subsection 3.8.1, pp. 152-155)

A firm chooses `x_i ∈ X_i` in the periods `i = 1, …, m`. The decision in period `i ≥ 2` must be at
least the realization of a random lower bound `z_i(x_{i-1})`, and the decision in period `1` at
least `z_1`. The present value is `∑ α_i f_i(x_i)`.

* `MyopicModel`: the data. A random lower bound is a function `z i x ω` of the previous decision and
  of a random element `ω`.
* `IsFeasiblePath`: feasibility of a sequence of decisions for given realizations `ω`.
* `IsMyopicPath`: each decision maximizes the profit of its own period over `X_i`.
* `IsDynamicMyopicPath`: the dynamic definition of p. 154, in which the lower bound is a constraint
  in each single-period problem.
* `MyopicConditions`: the hypotheses of Theorem 3.8.1 apart from the regularity conditions.
* `theorem_3_8_1_finite`, `theorem_3_8_1_compact`: **Theorem 3.8.1**, realization by realization.
  The module `MyopicRecursion` has the statements in expectation and for the dynamic program.
-/

namespace Topkis.DynamicStochastic

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- The data of the problem of Subsection 3.8.1 (Topkis, p. 152): the sets `X_i` of decisions, the
profits `f_i(x)`, the discount factors `α_i`, the initial lower bound `z_1`, and the lower bounds
`z_i(x, ω)` in period `i` after the decision `x` in period `i - 1` and the random event `ω`. -/
structure MyopicModel (α Ω : Type*) where
  X : ℕ → Set α
  f : α → ℕ → ℝ
  disc : ℕ → ℝ
  z₁ : α
  z : ℕ → α → Ω → α

variable {α Ω : Type*}

/-- The set of pairs `(x, i)` of a decision and a period with `x ∈ X_i` (Topkis, p. 154). -/
def MyopicModel.graph (M : MyopicModel α Ω) (m : ℕ) : Set (α × ℕ) :=
  {p | p.2 ∈ Set.Icc 1 m ∧ p.1 ∈ M.X p.2}

/-- The set of myopic decisions in period `i`: the maximizers of `f_i` on `X_i` (p. 153). -/
abbrev MyopicModel.myopic (M : MyopicModel α Ω) (i : ℕ) : Set α :=
  optimalSolutions M.f M.X i

variable (M : MyopicModel α Ω) (m : ℕ)

/-- A sequence of decisions is **feasible** for the realizations `ω` (Topkis, pp. 152-153). -/
structure IsFeasiblePath [LE α] (ω : ℕ → Ω) (x : ℕ → α) : Prop where
  mem : ∀ i ∈ Set.Icc 1 m, x i ∈ M.X i
  initial : M.z₁ ≤ x 1
  lower : ∀ i, 1 ≤ i → i < m → M.z (i + 1) (x i) (ω (i + 1)) ≤ x (i + 1)

/-- The present value of a sequence of decisions (Topkis, p. 153). -/
noncomputable def MyopicModel.profit (M : MyopicModel α Ω) (m : ℕ) (x : ℕ → α) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, M.disc i * M.f (x i) i

/-- A sequence of decisions is **optimal** for the realizations `ω`: it is feasible, and no feasible
sequence has a greater present value. -/
def IsOptimalPath [LE α] (M : MyopicModel α Ω) (m : ℕ) (ω : ℕ → Ω) (x : ℕ → α) : Prop :=
  IsFeasiblePath M m ω x ∧ ∀ y, IsFeasiblePath M m ω y → M.profit m y ≤ M.profit m x

/-- A sequence of **myopic** decisions (Topkis, p. 153). -/
def IsMyopicPath (M : MyopicModel α Ω) (m : ℕ) (x : ℕ → α) : Prop :=
  ∀ i ∈ Set.Icc 1 m, x i ∈ M.myopic i

/-- A sequence of myopic decisions under the **dynamic definition** (Topkis, p. 154): in each period
the profit of that period is maximized subject to the lower bound that results from the previous
decision. -/
structure IsDynamicMyopicPath [Preorder α] (ω : ℕ → Ω) (x : ℕ → α) : Prop where
  first : x 1 ∈ argmaxOn (fun y => M.f y 1) (M.X 1 ∩ Set.Ici M.z₁)
  next : ∀ i, 1 ≤ i → i < m →
    x (i + 1) ∈ argmaxOn (fun y => M.f y (i + 1))
      (M.X (i + 1) ∩ Set.Ici (M.z (i + 1) (x i) (ω (i + 1))))

/-! ### Myopic decisions are optimal when they are feasible -/

/-- No sequence of decisions in the sets `X_i` has a greater present value than a myopic one. -/
theorem myopic_profit_le {M : MyopicModel α Ω} {m : ℕ} (hd : ∀ i ∈ Set.Icc 1 m, 0 ≤ M.disc i)
    {x y : ℕ → α} (hx : IsMyopicPath M m x) (hy : ∀ i ∈ Set.Icc 1 m, y i ∈ M.X i) :
    M.profit m y ≤ M.profit m x :=
  Finset.sum_le_sum fun i hi => by
    have hi' : i ∈ Set.Icc 1 m := Finset.mem_Icc.1 hi
    exact mul_le_mul_of_nonneg_left ((hx i hi').2 _ (hy i hi')) (hd i hi')

/-- **Myopic decisions are optimal if and only if they are feasible** (Topkis, p. 153): the
conditions are `z_1 ≤ x_1` and `z_i(x_{i-1}) ≤ x_i`. -/
theorem claim_3_8_myopic_optimal_iff [LE α] {M : MyopicModel α Ω} {m : ℕ}
    (hd : ∀ i ∈ Set.Icc 1 m, 0 ≤ M.disc i) {ω : ℕ → Ω} {x : ℕ → α} (hx : IsMyopicPath M m x) :
    IsOptimalPath M m ω x ↔
      M.z₁ ≤ x 1 ∧ ∀ i, 1 ≤ i → i < m → M.z (i + 1) (x i) (ω (i + 1)) ≤ x (i + 1) :=
  ⟨fun h => ⟨h.1.initial, h.1.lower⟩, fun h => ⟨⟨fun i hi => (hx i hi).1, h.1, h.2⟩,
    fun _ hy => myopic_profit_le hd hx hy.mem⟩⟩

/-- **Sufficient conditions for feasibility** (Topkis, p. 153): the condition that some myopic
decision satisfies the lower bound holds if the lower bound is at most the previous decision and
some myopic decision is at least the previous decision. The latter holds if the set of myopic
decisions is increasing from period to period and nonempty. -/
theorem claim_3_8_sufficient [Lattice α] {M : MyopicModel α Ω} {m i : ℕ} (h1 : 1 ≤ i) (h2 : i < m)
    {x : α} (hx : x ∈ M.myopic i) {ω : Ω} (hz : M.z (i + 1) x ω ≤ x) :
    ((Set.Ici x ∩ M.myopic (i + 1)).Nonempty →
      (Set.Ici (M.z (i + 1) x ω) ∩ M.myopic (i + 1)).Nonempty) ∧
    (IncreasingCorrOn M.myopic (Set.Icc 1 m) → (M.myopic (i + 1)).Nonempty →
      (Set.Ici x ∩ M.myopic (i + 1)).Nonempty) := by
  refine ⟨fun ⟨y, hy, hy'⟩ => ⟨y, hz.trans hy, hy'⟩, fun hinc ⟨y, hy⟩ => ?_⟩
  exact ⟨x ⊔ y, le_sup_left,
    (hinc ⟨h1, h2.le⟩ ⟨by omega, h2⟩ (Nat.le_succ i) hx hy).2⟩

/-- **The assumption on the sets of decisions** (Topkis, p. 154): that `X_i` is increasing in `i`
and nonempty is equivalent to the set of pairs `(x, i)` being a sublattice and each `X_i` being
nonempty. -/
theorem claim_3_8_graph_sublattice [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (hne : ∀ i ∈ Set.Icc 1 m, (M.X i).Nonempty) :
    IncreasingCorrOn M.X (Set.Icc 1 m) ↔ IsSublattice (M.graph m) := by
  constructor
  · intro h
    have key : ∀ (x y : α) (i j : ℕ), (x, i) ∈ M.graph m → (y, j) ∈ M.graph m → i ≤ j →
        (x ⊓ y, i) ∈ M.graph m ∧ (x ⊔ y, j) ∈ M.graph m := fun x y i j hx hy hij =>
      ⟨⟨hx.1, (h hx.1 hy.1 hij hx.2 hy.2).1⟩, ⟨hy.1, (h hx.1 hy.1 hij hx.2 hy.2).2⟩⟩
    constructor
    · rintro ⟨x, i⟩ hx ⟨y, j⟩ hy
      rcases le_total i j with hij | hij
      · rw [Prod.mk_sup_mk, sup_eq_right.2 hij]
        exact (key x y i j hx hy hij).2
      · rw [Prod.mk_sup_mk, sup_eq_left.2 hij, sup_comm]
        exact (key y x j i hy hx hij).2
    · rintro ⟨x, i⟩ hx ⟨y, j⟩ hy
      rcases le_total i j with hij | hij
      · rw [Prod.mk_inf_mk, inf_eq_left.2 hij]
        exact (key x y i j hx hy hij).1
      · rw [Prod.mk_inf_mk, inf_eq_right.2 hij, inf_comm]
        exact (key y x j i hy hx hij).1
  · intro h i hi j hj hij x hx y hy
    have h1 := theorem_2_4_5_a h (show i ∈ {t | (sectionAt (M.graph m) t).Nonempty} from
      (hne i hi).imp fun _ h => ⟨hi, h⟩) (show j ∈ {t | (sectionAt (M.graph m) t).Nonempty} from
      (hne j hj).imp fun _ h => ⟨hj, h⟩) hij (a := x) ⟨hi, hx⟩ (b := y) ⟨hj, hy⟩
    exact ⟨h1.1.2, h1.2.2⟩

/-! ### Theorem 3.8.1 -/

/-- The hypotheses of **Theorem 3.8.1** (Topkis, p. 154) apart from the regularity conditions: some
myopic decision in period `1` satisfies the initial lower bound, the lower bound in period `i + 1`
is never above the decision in period `i`, the sets `X_i` are increasing in `i`, and the profit is
supermodular in the decision and the period. -/
structure MyopicConditions [Lattice α] (M : MyopicModel α Ω) (m : ℕ) : Prop where
  periods : 1 ≤ m
  disc_nonneg : ∀ i ∈ Set.Icc 1 m, 0 ≤ M.disc i
  initial : (Set.Ici M.z₁ ∩ M.myopic 1).Nonempty
  lower : ∀ i, 1 ≤ i → i < m → ∀ x ∈ M.X i, ∀ ω, M.z (i + 1) x ω ≤ x
  nonempty : ∀ i ∈ Set.Icc 1 m, (M.X i).Nonempty
  increasing : IncreasingCorrOn M.X (Set.Icc 1 m)
  supermodular : SupermodularOn (fun p : α × ℕ => M.f p.1 p.2) (M.graph m)

/-- The sets of myopic decisions are increasing in the period (Theorem 2.8.2). -/
theorem myopic_increasing_solvable [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) :
    IncreasingCorrOn M.myopic (solvableSet M.f M.X (Set.Icc 1 m)) := by
  have hsec : ∀ i ∈ Set.Icc 1 m, sectionAt (M.graph m) i = M.X i := fun i hi =>
    Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  intro i hi j hj hij
  have h3 := theorem_2_8_2 ((claim_3_8_graph_sublattice h.nonempty).1 h.increasing) h.supermodular
    (show (optimalSolutions M.f (sectionAt (M.graph m)) i).Nonempty by
      rw [optimalSolutions, hsec i hi.1]
      exact hi.2)
    (show (optimalSolutions M.f (sectionAt (M.graph m)) j).Nonempty by
      rw [optimalSolutions, hsec j hj.1]
      exact hj.2) hij
  rwa [optimalSolutions, optimalSolutions, hsec i hi.1, hsec j hj.1] at h3

/-- **Greatest and least myopic decisions**, finite case (Topkis, p. 154, proof of Theorem 3.8.1):
they exist in each period and are increasing in the period. -/
theorem myopic_extremes_finite [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hfin : ∀ i ∈ Set.Icc 1 m, (M.X i).Finite) :
    IncreasingExtremes M.myopic (Set.Icc 1 m) :=
  extremes_of_finite (myopic_increasing_solvable h) h.nonempty hfin

/-- **Greatest and least myopic decisions**, compact case (Topkis, p. 154, proof of Theorem 3.8.1):
they exist in each period and are increasing in the period. -/
theorem myopic_extremes_compact [Lattice α] [TopologicalSpace α] [ClosedIciTopology α]
    [ClosedIicTopology α] {M : MyopicModel α Ω} {m : ℕ} (h : MyopicConditions M m)
    (hc : ∀ i ∈ Set.Icc 1 m, IsCompact (M.X i))
    (husc : ∀ i ∈ Set.Icc 1 m, UpperSemicontinuousOn (fun x => M.f x i) (M.X i)) :
    IncreasingExtremes M.myopic (Set.Icc 1 m) :=
  extremes_of_compact (myopic_increasing_solvable h) h.nonempty hc husc

/-- The sets of myopic decisions are increasing in the period when each is nonempty. -/
theorem myopic_increasing [Lattice α] {M : MyopicModel α Ω} {m : ℕ} (h : MyopicConditions M m)
    (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) :
    IncreasingCorrOn M.myopic (Set.Icc 1 m) :=
  fun _ hi _ hj hij =>
    myopic_increasing_solvable h ⟨hi, hE.nonempty _ hi⟩ ⟨hj, hE.nonempty _ hj⟩ hij

/-- A myopic sequence that is increasing over time and satisfies the initial lower bound is optimal
for all realizations of the lower bounds. -/
theorem myopic_monotone_optimal [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) {x : ℕ → α} (hx : IsMyopicPath M m x)
    (hmono : ∀ i, 1 ≤ i → i < m → x i ≤ x (i + 1)) (h1 : M.z₁ ≤ x 1) (ω : ℕ → Ω) :
    IsOptimalPath M m ω x :=
  (claim_3_8_myopic_optimal_iff h.disc_nonneg hx).2 ⟨h1, fun i hi1 hi2 =>
    (h.lower i hi1 hi2 _ (hx i ⟨hi1, hi2.le⟩).1 _).trans (hmono i hi1 hi2)⟩

/-- **Theorem 3.8.1** given that greatest myopic decisions exist and increase with the period: the
sequence of greatest myopic decisions is optimal for all realizations of the lower bounds. -/
theorem myopic_greatest_optimal [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {x : ℕ → α}
    (hx : ∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (x i)) (ω : ℕ → Ω) :
    IsOptimalPath M m ω x := by
  obtain ⟨y, hy1, hy2⟩ := h.initial
  exact myopic_monotone_optimal h (fun i hi => (hx i hi).1) (fun i h1 h2 =>
    hE.monotone_greatest x hx ⟨h1, h2.le⟩ ⟨by omega, h2⟩ (Nat.le_succ i))
    (le_trans hy1 ((hx 1 ⟨le_rfl, h.periods⟩).2 hy2)) ω

/-- A sequence of greatest myopic decisions. -/
theorem exists_greatest_path [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) :
    ∃ x : ℕ → α, ∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (x i) := by
  have : Nonempty α := ⟨M.z₁⟩
  have h1 : ∀ i, ∃ x, i ∈ Set.Icc 1 m → IsGreatest (M.myopic i) x := fun i => by
    by_cases hi : i ∈ Set.Icc 1 m
    · exact (hE.exists_isGreatest i hi).imp fun _ h _ => h
    · exact ⟨M.z₁, fun h => (hi h).elim⟩
  choose x hx using h1
  exact ⟨x, hx⟩

/-- **Theorem 3.8.1**, finite case (Topkis, p. 154): if the sets `X_i` are finite, a greatest myopic
decision exists for each period, and these decisions are increasing in the period and optimal for
all realizations of the lower bounds. -/
theorem theorem_3_8_1_finite [Lattice α] {M : MyopicModel α Ω} {m : ℕ} (h : MyopicConditions M m)
    (hfin : ∀ i ∈ Set.Icc 1 m, (M.X i).Finite) :
    ∃ x : ℕ → α, (∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (x i)) ∧
      MonotoneOn x (Set.Icc 1 m) ∧ ∀ ω, IsOptimalPath M m ω x := by
  have hE := myopic_extremes_finite h hfin
  obtain ⟨x, hx⟩ := exists_greatest_path hE
  exact ⟨x, hx, hE.monotone_greatest x hx, myopic_greatest_optimal h hE hx⟩

/-- **Theorem 3.8.1**, compact case (Topkis, p. 154): if the sets `X_i` are compact, as in `ℝⁿ`, and
each profit is upper semicontinuous on `X_i`, a greatest myopic decision exists for each period, and
these decisions are increasing in the period and optimal for all realizations of the lower
bounds. -/
theorem theorem_3_8_1_compact [Lattice α] [TopologicalSpace α] [ClosedIciTopology α]
    [ClosedIicTopology α] {M : MyopicModel α Ω} {m : ℕ} (h : MyopicConditions M m)
    (hc : ∀ i ∈ Set.Icc 1 m, IsCompact (M.X i))
    (husc : ∀ i ∈ Set.Icc 1 m, UpperSemicontinuousOn (fun x => M.f x i) (M.X i)) :
    ∃ x : ℕ → α, (∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (x i)) ∧
      MonotoneOn x (Set.Icc 1 m) ∧ ∀ ω, IsOptimalPath M m ω x := by
  have hE := myopic_extremes_compact h hc husc
  obtain ⟨x, hx⟩ := exists_greatest_path hE
  exact ⟨x, hx, hE.monotone_greatest x hx, myopic_greatest_optimal h hE hx⟩

/-! ### The text after Theorem 3.8.1 -/

/-- **Least myopic decisions** (Topkis, p. 154): if the least myopic decision of period `1`
satisfies the initial lower bound, the least myopic decisions of all periods are optimal. -/
theorem claim_3_8_least_optimal [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {x : ℕ → α}
    (hx : ∀ i ∈ Set.Icc 1 m, IsLeast (M.myopic i) (x i)) (h1 : M.z₁ ≤ x 1) (ω : ℕ → Ω) :
    IsOptimalPath M m ω x :=
  myopic_monotone_optimal h (fun i hi => (hx i hi).1) (fun i h1 h2 =>
    hE.monotone_least x hx ⟨h1, h2.le⟩ ⟨by omega, h2⟩ (Nat.le_succ i)) h1 ω

/-- **The dynamic definition** (Topkis, p. 154): myopic decisions in the dynamic sense are feasible,
and if they are also myopic in the first sense they are optimal. -/
theorem claim_3_8_dynamic_feasible [Preorder α] {M : MyopicModel α Ω} {m : ℕ} {ω : ℕ → Ω}
    {x : ℕ → α} (hx : IsDynamicMyopicPath M m ω x) : IsFeasiblePath M m ω x ∧
      ((∀ i ∈ Set.Icc 1 m, 0 ≤ M.disc i) → IsMyopicPath M m x → IsOptimalPath M m ω x) := by
  have hf : IsFeasiblePath M m ω x := by
    refine ⟨fun i hi => ?_, hx.first.1.2, fun i h1 h2 => (hx.next i h1 h2).1.2⟩
    obtain ⟨h1, h2⟩ := hi
    rcases h1.eq_or_lt with rfl | h1
    · exact hx.first.1.1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (hx.next j (by omega) (by omega)).1.1
  exact ⟨hf, fun hd hm => ⟨hf, fun y hy => myopic_profit_le hd hm hy.mem⟩⟩

/-- A maximizer over a smaller set that contains a maximizer over the larger set is a maximizer over
the larger set. -/
theorem myopic_argmax_of_inter {f : α → ℝ} {S C : Set α} {x y : α} (hx : x ∈ argmaxOn f (S ∩ C))
    (hy : y ∈ argmaxOn f S) (hyC : y ∈ C) : x ∈ argmaxOn f S :=
  ⟨hx.1.1, fun w hw => (hy.2 w hw).trans (hx.2 y ⟨hy.1, hyC⟩)⟩

/-- **Theorem 3.8.1 with the dynamic definition** (Topkis, p. 155), in a strong form: under the
hypotheses of Theorem 3.8.1 each sequence of decisions that is myopic in the dynamic sense is myopic
in the first sense and optimal. -/
theorem claim_3_8_dynamic_optimal [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {ω : ℕ → Ω}
    {x : ℕ → α} (hx : IsDynamicMyopicPath M m ω x) :
    IsMyopicPath M m x ∧ IsOptimalPath M m ω x := by
  have key : ∀ n, n + 1 ≤ m → x (n + 1) ∈ M.myopic (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨y, hy1, hy2⟩ := h.initial
      exact myopic_argmax_of_inter hx.first hy2 hy1
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      obtain ⟨y, hy⟩ := hE.nonempty (n + 1 + 1) ⟨by omega, hn⟩
      have h2 := (myopic_increasing h hE (s := n + 1) ⟨by omega, by omega⟩ (t := n + 1 + 1)
        ⟨by omega, hn⟩ (Nat.le_succ _) h1 hy).2
      exact myopic_argmax_of_inter (hx.next (n + 1) (by omega) (by omega)) h2
        ((h.lower (n + 1) (by omega) (by omega) _ h1.1 _).trans le_sup_left)
  have hm : IsMyopicPath M m x := fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := hi.1; omega⟩
    exact key j hi.2
  exact ⟨hm, (claim_3_8_dynamic_feasible hx).2 h.disc_nonneg hm⟩

/-- **Theorem 3.8.1 with the dynamic definition** (Topkis, p. 155), existence: the greatest myopic
decisions are myopic in the dynamic sense for all realizations, and they are at least as great as
each sequence that is myopic in the dynamic sense. -/
theorem claim_3_8_dynamic_greatest [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {x : ℕ → α}
    (hx : ∀ i ∈ Set.Icc 1 m, IsGreatest (M.myopic i) (x i)) (ω : ℕ → Ω) :
    IsDynamicMyopicPath M m ω x ∧
      ∀ y, IsDynamicMyopicPath M m ω y → ∀ i ∈ Set.Icc 1 m, y i ≤ x i := by
  have ho := (myopic_greatest_optimal h hE hx ω).1
  refine ⟨⟨⟨⟨ho.mem 1 ⟨le_rfl, h.periods⟩, ho.initial⟩, fun y hy =>
    (hx 1 ⟨le_rfl, h.periods⟩).1.2 y hy.1⟩, fun i h1 h2 => ?_⟩, fun y hy i hi =>
    (hx i hi).2 ((claim_3_8_dynamic_optimal h hE hy).1 i hi)⟩
  exact ⟨⟨ho.mem _ ⟨by omega, h2⟩, ho.lower i h1 h2⟩, fun y hy =>
    (hx (i + 1) ⟨by omega, h2⟩).1.2 y hy.1⟩

/-- **Information needed in period 1** (Topkis, p. 155): each myopic decision `y` in period `1` with
`z_1 ≤ y`, which is found from `z_1`, `X_1` and `f_1` alone, is the first decision of a sequence
that is optimal for the problem with `m` periods, for all realizations of the lower bounds. -/
theorem claim_3_8_first_period [Lattice α] {M : MyopicModel α Ω} {m : ℕ}
    (h : MyopicConditions M m) (hE : IncreasingExtremes M.myopic (Set.Icc 1 m)) {y : α}
    (hy : y ∈ M.myopic 1) (hz : M.z₁ ≤ y) :
    ∃ x : ℕ → α, x 1 = y ∧ IsMyopicPath M m x ∧ ∀ ω, IsOptimalPath M m ω x := by
  obtain ⟨g, hg⟩ := exists_greatest_path hE
  -- continue with the greatest myopic decisions
  have hle : y ≤ g 1 := (hg 1 ⟨le_rfl, h.periods⟩).2 hy
  let x : ℕ → α := fun i => if i = 1 then y else g i
  have hx1 : x 1 = y := by simp only [x, ↓reduceIte]
  have hx : ∀ i, i ≠ 1 → x i = g i := fun i hi => by simp only [x, hi, ↓reduceIte]
  have hm : IsMyopicPath M m x := fun i hi => by
    by_cases h1 : i = 1
    · rw [h1, hx1]
      exact hy
    · rw [hx i h1]
      exact (hg i hi).1
  refine ⟨x, hx1, hm, myopic_monotone_optimal h hm (fun i h1 h2 => ?_) (hx1 ▸ hz)⟩
  have hs := hE.monotone_greatest g hg ⟨h1, h2.le⟩ ⟨by omega, h2⟩ (Nat.le_succ i)
  rw [hx (i + 1) (by omega)]
  by_cases h3 : i = 1
  · subst h3
    rw [hx1]
    exact hle.trans hs
  · rw [hx i h3]
    exact hs

/-! ### Examples -/

/-- **Why the discount factors are explicit** (Topkis, p. 152): that `f_i(x)` is supermodular in
`(x, i)` does not imply that `α_i f_i(x)` is, for discount factors `α_i ≥ 0`. -/
theorem claim_3_8_discount_not_supermodular : ∃ (f : ℝ × ℕ → ℝ) (a : ℕ → ℝ), (∀ i, 0 ≤ a i) ∧
    SupermodularOn f Set.univ ∧ ¬ SupermodularOn (fun p => a p.2 * f p) Set.univ := by
  refine ⟨fun p => p.1, fun i => if i = 0 then 1 else 0, fun i => ?_, fun p _ q _ => ?_,
    fun h => ?_⟩
  · dsimp only
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · exact (max_add_min p.1 q.1).ge
  · have h1 := h (x := (1, 0)) trivial (y := (0, 1)) trivial
    norm_num at h1

/-- Data with two decisions `0, 1` in each period, no profit, the initial lower bound `a`, and the
lower bound `z_i(x) = x`. -/
def idleModel (a : ℝ) : MyopicModel ℝ Unit where
  X _ := {0, 1}
  f _ _ := 0
  disc _ := 1
  z₁ := a
  z _ x _ := x

/-- Each decision is myopic in `idleModel`. -/
theorem idleModel_myopic (a : ℝ) (i : ℕ) : (idleModel a).myopic i = {0, 1} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ _ => le_rfl⟩⟩

/-- The hypotheses of Theorem 3.8.1 hold for `idleModel a` with `a ≤ 1` and two periods. -/
theorem idleModel_conditions {a : ℝ} (ha : a ≤ 1) : MyopicConditions (idleModel a) 2 where
  periods := one_le_two
  disc_nonneg _ _ := zero_le_one
  initial := ⟨1, ha, by simp [idleModel_myopic]⟩
  lower _ _ _ _ _ _ := le_rfl
  nonempty _ _ := ⟨0, .inl rfl⟩
  increasing := by
    rintro i _ j _ _ x (rfl | rfl) y (rfl | rfl) <;> simp [idleModel]
  supermodular _ _ _ _ := le_rfl

/-- **Least myopic decisions may not be optimal** (Topkis, p. 154): under the hypotheses of Theorem
3.8.1 the initial lower bound can make them infeasible. -/
theorem claim_3_8_least_may_fail : ∃ M : MyopicModel ℝ Unit, MyopicConditions M 2 ∧
    (∀ i ∈ Set.Icc 1 2, (M.X i).Finite) ∧ (∀ i ∈ Set.Icc 1 2, IsLeast (M.myopic i) 0) ∧
      ∀ ω, ¬ IsFeasiblePath M 2 ω fun _ => 0 := by
  refine ⟨idleModel 1, idleModel_conditions le_rfl, fun _ _ => Set.toFinite ({0, 1} : Set ℝ),
    fun i _ => ?_, fun ω h => absurd h.initial (by norm_num [idleModel])⟩
  rw [idleModel_myopic]
  refine ⟨.inl rfl, ?_⟩
  rintro x (rfl | rfl) <;> norm_num

/-- **Myopic decisions in the first sense may be infeasible although feasible myopic decisions
exist** (Topkis, p. 155), under the hypotheses of Theorem 3.8.1. -/
theorem claim_3_8_myopic_may_be_infeasible : ∃ M : MyopicModel ℝ Unit, MyopicConditions M 2 ∧
    (∃ x, IsMyopicPath M 2 x ∧ ∀ ω, IsFeasiblePath M 2 ω x) ∧
      ∃ x, IsMyopicPath M 2 x ∧ ∀ ω, ¬ IsFeasiblePath M 2 ω x := by
  refine ⟨idleModel 0, idleModel_conditions zero_le_one, ⟨fun _ => 0, fun i _ => ?_, fun ω =>
    ⟨fun i _ => .inl rfl, le_rfl, fun i _ _ => le_rfl⟩⟩, fun i => if i = 1 then 1 else 0,
    fun i _ => ?_, fun ω h => ?_⟩
  · rw [idleModel_myopic]
    exact .inl rfl
  · rw [idleModel_myopic]
    dsimp only
    split_ifs
    · exact .inr rfl
    · exact .inl rfl
  · have := h.lower 1 le_rfl one_lt_two
    norm_num [idleModel] at this

end Topkis.DynamicStochastic
