/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.Definitions
import CERationalDemand.AfriatInequalities
import CEAbstractChoice.Definitions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Field

/-!
# Weak rationalization of demand data

Chambers and Echenique, *Revealed Preference Theory*, §3.1, pp. 34-38: the demand correspondence,
the identification of a consumption dataset with a choice function of Chapter 2, the equivalent
forms of GARP, Theorem 3.1 and Remarks 3.2 and 3.3.

`theorem_3_1` holds for every consumption space in the sense of p. 34 (no convexity) and for any
number of observations. It follows from `strictlyMonotonic_rationalizable_iff`, which is valid for
an arbitrary set `X` of bundles and contains the modification needed for discrete spaces: the
strict relation then says that a larger bundle is affordable, not that the expenditure is smaller.

Departures. Theorem 3.1 needs at least one good: without goods every relation fails to be
monotonic (`theorem_3_1_needs_goods`). The statement on p. 36 that WARP is equivalent to the axiom
of Chapter 2 holds for the revealed preference pair of §2.3 (`claim_3_1_warp_iff_section_2_3`); the
axiom of p. 19 is stronger (`claim_3_1_warp_of_weakAxiom`, `claim_3_1_weakAxiom_printed_false`).
-/

namespace CE.RationalDemand

open CE.Foundations Relation

/-! ### Consumption spaces and demand -/

/-- The nonnegative orthant is a consumption space. -/
theorem isConsumptionSpace_nonneg (ι : Type*) : IsConsumptionSpace {x : ι → ℝ | 0 ≤ x} :=
  ⟨fun _ h => h, fun _ hx ε hε => ⟨ε / 2, half_pos hε, half_lt_self hε, fun i =>
    add_nonneg (hx i) (half_pos hε).le⟩⟩

/-- Bundles with nonnegative integer entries, `ℤⁿ₊` (p. 37). -/
def integerBundles (ι : Type*) : Set (ι → ℝ) := {x | ∃ z : ι → ℕ, x = fun i => (z i : ℝ)}

/-- `ℤⁿ₊` is not a consumption space in the sense of p. 34 when there is at least one good. -/
theorem not_isConsumptionSpace_integerBundles (ι : Type*) [Nonempty ι] :
    ¬ IsConsumptionSpace (integerBundles ι) := by
  intro h
  obtain ⟨δ, h0, h1, z, hz⟩ := h.add_mem 0 ⟨0, by ext; simp⟩ 1 one_pos
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := congrFun hz i
  simp only [Pi.add_apply, Pi.zero_apply, zero_add] at this
  rw [this] at h0 h1
  have h2 : 0 < z i := by exact_mod_cast h0
  have h3 : z i < 1 := by exact_mod_cast h1
  lia

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-- The **demand correspondence** of a preference relation (Chambers-Echenique, p. 34). -/
def demand (R : X → X → Prop) (p : ι → ℝ) (m : ℝ) : Set X :=
  {x | p ⬝ᵥ (x : ι → ℝ) ≤ m ∧ ∀ y : X, StrictPart R y x → m < p ⬝ᵥ (y : ι → ℝ)}

/-- The demand correspondence is a **demand function** (p. 35) when it is single-valued at all
strictly positive prices and nonnegative incomes. -/
def IsDemandFunction (R : X → X → Prop) : Prop :=
  ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∀ m, 0 ≤ m → ∃ x, demand R p m = {x}

/-- With one good, "more is better" generates the demand function `m / p`. -/
theorem isDemandFunction_one_good :
    IsDemandFunction (X := {x : Fin 1 → ℝ | 0 ≤ x}) fun x y => (y : Fin 1 → ℝ) 0 ≤
      (x : Fin 1 → ℝ) 0 := by
  intro p hp m hm
  have h0 := hp 0
  refine ⟨⟨fun _ => m / p 0, fun _ => div_nonneg hm h0.le⟩, Set.ext fun x => ?_⟩
  simp only [demand, StrictPart, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, not_le, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine Subtype.ext (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    refine le_antisymm ((le_div_iff₀' h0).2 h1) (not_lt.1 fun hlt => ?_)
    refine (h2 ⟨fun _ => m / p 0, fun _ => div_nonneg hm h0.le⟩ ⟨hlt.le, hlt⟩).ne' ?_
    exact mul_div_cancel₀ m h0.ne'
  · rintro rfl
    refine ⟨(mul_div_cancel₀ m h0.ne').le, fun y hy => ?_⟩
    exact (div_lt_iff₀' h0).1 hy.2

/-- Cheaper than `m` stays cheaper after a small increase of all goods. -/
theorem exists_affordable_gt (hX : IsConsumptionSpace X) {x p : ι → ℝ} (hx : x ∈ X) {m : ℝ}
    (h : p ⬝ᵥ x < m) : ∃ z ∈ X, StrongLT x z ∧ p ⬝ᵥ z < m := by
  have hs : 0 < |∑ i, p i| + 1 := by positivity
  obtain ⟨δ, h0, h1, hmem⟩ := hX.add_mem x hx ((m - p ⬝ᵥ x) / (|∑ i, p i| + 1))
    (div_pos (sub_pos.2 h) hs)
  refine ⟨_, hmem, fun i => lt_add_of_pos_right _ h0, ?_⟩
  have h2 : p ⬝ᵥ (fun _ => δ) = (∑ i, p i) * δ := by simp [dotProduct, Finset.sum_mul]
  rw [dotProduct_add, h2]
  have h3 := (lt_div_iff₀ hs).1 h1
  nlinarith [le_abs_self (∑ i, p i)]

/-- With locally nonsatiated preferences a bundle that costs less than `m` is worse than some
other bundle that costs less than `m`. -/
theorem exists_affordable_better {R : X → X → Prop} (hR : LocallyNonsatiated R) (x : X)
    {p : ι → ℝ} {m : ℝ} (h : p ⬝ᵥ (x : ι → ℝ) < m) :
    ∃ y : X, p ⬝ᵥ (y : ι → ℝ) < m ∧ StrictPart R y x := by
  have ho : IsOpen {y : ι → ℝ | p ⬝ᵥ y < m} := by
    have hc : Continuous fun y : ι → ℝ => ∑ i, p i * y i := by fun_prop
    exact isOpen_lt hc continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho x h
  obtain ⟨y, hy, hs⟩ := hR x ε hε
  exact ⟨y, hb (by rwa [Metric.mem_ball, dist_comm]), hs⟩

/-- Local nonsatiation makes the consumer spend the whole income: this is the implicit assumption
behind "income equals expenditure", p. 35. -/
theorem claim_3_1_income_exhausted {R : X → X → Prop} (hR : LocallyNonsatiated R) {p : ι → ℝ}
    {m : ℝ} {x : X} (hx : x ∈ demand R p m) : p ⬝ᵥ (x : ι → ℝ) = m := by
  refine le_antisymm hx.1 (not_lt.1 fun h => ?_)
  obtain ⟨y, hy, hs⟩ := exists_affordable_better hR x h
  exact (hx.2 y hs).not_gt hy

namespace Dataset

variable (D : Dataset κ X)

/-- The chosen bundle as an element of the consumption space. -/
def bundle (k : κ) : X := ⟨D.x k, D.mem k⟩

/-- The matrix `p k · (x l - x k)` of the dataset. -/
def excess (k l : κ) : ℝ := D.p k ⬝ᵥ (D.x l - D.x k)

/-- The budget `B_k = {y ∈ X : p k · y ≤ p k · x k}`, p. 36. -/
def budget (k : κ) : Set X := {y | D.p k ⬝ᵥ (y : ι → ℝ) ≤ D.p k ⬝ᵥ D.x k}

/-- The choice function identified with the dataset, p. 36. -/
def toChoice : AbstractChoice.ChoiceFunction X where
  budgets := Set.range D.budget
  choice B := {x | ∃ k, D.budget k = B ∧ x = D.bundle k}
  budget_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨D.bundle k, le_refl (D.p k ⬝ᵥ D.x k)⟩
  choice_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨D.bundle k, k, rfl, rfl⟩
  choice_subset := by
    rintro _ - _ ⟨k, rfl, rfl⟩
    exact le_refl (D.p k ⬝ᵥ D.x k)

variable {D}

theorem excess_nonpos_iff {k l : κ} : D.excess k l ≤ 0 ↔ D.p k ⬝ᵥ D.x l ≤ D.p k ⬝ᵥ D.x k := by
  rw [excess, dotProduct_sub, sub_nonpos]

theorem excess_neg_iff {k l : κ} : D.excess k l < 0 ↔ D.p k ⬝ᵥ D.x l < D.p k ⬝ᵥ D.x k := by
  rw [excess, dotProduct_sub, sub_neg]

theorem excess_self (k : κ) : D.excess k k = 0 := by simp [excess]

/-- `≻ᴿ ⊆ ≽ᴿ`, p. 36. -/
theorem revealed_isOrderPair : IsOrderPair D.Revealed D.StrictlyRevealed :=
  fun _ _ ⟨k, h, h'⟩ => ⟨k, h, h'.le⟩

theorem p_mono (D : Dataset κ X) (k : κ) {x y : ι → ℝ} (h : x ≤ y) :
    D.p k ⬝ᵥ x ≤ D.p k ⬝ᵥ y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (D.price_pos k i).le

theorem p_strictMono (D : Dataset κ X) (k : κ) {x y : ι → ℝ} (h : x < y) :
    D.p k ⬝ᵥ x < D.p k ⬝ᵥ y := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (D.price_pos k j).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (D.price_pos k i)⟩

/-! ### Equivalent forms of the axioms -/

/-- GARP depends only on the matrix `p k · (x l - x k)`. -/
theorem garp_iff_matrixGARP : D.GARP ↔ MatrixGARP D.excess := by
  constructor
  · intro h k l hkl hlk
    refine h (D.x k) (D.x l) (ReflTransGen.lift D.x (fun a b hab => ?_) _ _ hkl)
      ⟨l, rfl, excess_neg_iff.1 hlk⟩
    exact ⟨a, rfl, excess_nonpos_iff.1 hab⟩
  · rintro h x y hxy ⟨l, hl, hs⟩
    have key : ∃ k, x = D.x k ∧ ReflTransGen (fun k l => D.excess k l ≤ 0) k l := by
      clear hs
      induction hxy using ReflTransGen.head_induction_on with
      | refl => exact ⟨l, hl, ReflTransGen.refl⟩
      | head hac _ ih =>
        obtain ⟨k, rfl, hk⟩ := ih
        obtain ⟨m, rfl, hm⟩ := hac
        exact ⟨m, rfl, ReflTransGen.head (excess_nonpos_iff.2 hm) hk⟩
    obtain ⟨k, rfl, hk⟩ := key
    exact h k l hk (excess_neg_iff.2 hs)

theorem warp_iff_matrixWARP : D.WARP ↔ MatrixWARP D.excess := by
  simp only [WARP, MatrixWARP, excess_nonpos_iff, excess_neg_iff]

theorem GARP.warp (h : D.GARP) : D.WARP :=
  warp_iff_matrixWARP.2 (garp_iff_matrixGARP.1 h).matrixWARP

/-- WARP says that no `x`, `y` satisfy `x ≽ᴿ y` and `y ≻ᴿ x`, p. 36. -/
theorem claim_3_1_warp_iff : D.WARP ↔ ¬ ∃ x y, D.Revealed x y ∧ D.StrictlyRevealed y x := by
  constructor
  · rintro h ⟨_, _, ⟨k, rfl, hk⟩, l, rfl, hl⟩
    exact h k l hk hl
  · exact fun h k l hk hl => h ⟨_, _, ⟨k, rfl, hk⟩, l, rfl, hl⟩

/-- GARP through the indirect revealed preference relation `(≽ᴿ)ᵀ`, p. 37. -/
theorem claim_3_1_garp_iff_transGen :
    D.GARP ↔ ∀ x y, TransGen D.Revealed x y → ¬ D.StrictlyRevealed y x := by
  rw [GARP, claim_1_3_acyclic_iff_transGen revealed_isOrderPair]
  exact ⟨fun h x y hxy hyx => h ⟨x, y, hxy, hyx⟩, fun h ⟨x, y, hxy, hyx⟩ => h x y hxy hyx⟩

/-- GARP through sequences of data points `k 0, …, k (L - 1)`, `k L = k 0`, p. 37: if every bundle
is affordable at the preceding observation, all the inequalities are equalities. -/
theorem claim_3_1_garp_iff_seq : D.GARP ↔ ∀ (L : ℕ) (k : ℕ → κ), k L = k 0 →
    (∀ i < L, D.p (k i) ⬝ᵥ D.x (k (i + 1)) ≤ D.p (k i) ⬝ᵥ D.x (k i)) →
      ∀ i < L, D.p (k i) ⬝ᵥ D.x (k (i + 1)) = D.p (k i) ⬝ᵥ D.x (k i) := by
  rw [garp_iff_matrixGARP, matrixGARP_iff_seq]
  simp only [excess, dotProduct_sub, sub_nonpos, sub_eq_zero]

/-- The strict relation `≻ᴿ` is asymmetric under GARP, p. 37. -/
theorem claim_3_1_strict_asymm (h : D.GARP) : AsymmetricRel D.StrictlyRevealed :=
  fun x y hxy => h x y (ReflTransGen.single (revealed_isOrderPair x y hxy))

/-! ### The choice function of a dataset -/

/-- The revealed preference relation of the dataset is that of its choice function, p. 36. -/
theorem claim_3_1_revealed_iff (x y : X) : D.toChoice.Revealed x y ↔ D.Revealed x y := by
  constructor
  · rintro ⟨_, -, -, hy, k, rfl, rfl⟩
    exact ⟨k, rfl, hy⟩
  · rintro ⟨k, hx, hy⟩
    obtain rfl : x = D.bundle k := Subtype.ext hx
    exact ⟨_, ⟨k, rfl⟩, le_refl (D.p k ⬝ᵥ D.x k), hy, k, rfl, rfl⟩

/-- The strict relation of §2.3 for the order pair `⟨≥, >⟩` coincides with `≻ᴿ`, p. 36 and
condition 2) on p. 37. This uses the property of consumption spaces on p. 34. -/
theorem claim_3_1_strictlyRevealed_iff (hX : IsConsumptionSpace X) (x y : X) :
    (∃ B ∈ D.toChoice.budgets, ∃ z ∈ B, x ∈ B ∧ y ∈ B ∧ x ∈ D.toChoice.choice B ∧
      (y : ι → ℝ) < z) ↔ D.StrictlyRevealed x y := by
  constructor
  · rintro ⟨_, -, z, hz, -, -, ⟨k, rfl, rfl⟩, hyz⟩
    exact ⟨k, rfl, (D.p_strictMono k hyz).trans_le hz⟩
  · rintro ⟨k, hx, hy⟩
    obtain rfl : x = D.bundle k := Subtype.ext hx
    obtain ⟨z, hz, hyz, hzm⟩ := exists_affordable_gt hX y.2 hy
    have : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      simp [dotProduct] at hy
    exact ⟨_, ⟨k, rfl⟩, ⟨z, hz⟩, hzm.le, le_refl (D.p k ⬝ᵥ D.x k), hy.le, ⟨k, rfl, rfl⟩,
      lt_of_strongLT hyz⟩

/-- The same for the order pair `⟨≥, ≫⟩`, p. 37. -/
theorem claim_3_1_strictlyRevealed_iff_strong [Nonempty ι] (hX : IsConsumptionSpace X) (x y : X) :
    (∃ B ∈ D.toChoice.budgets, ∃ z ∈ B, x ∈ B ∧ y ∈ B ∧ x ∈ D.toChoice.choice B ∧
      StrongLT (y : ι → ℝ) z) ↔ D.StrictlyRevealed x y := by
  constructor
  · rintro ⟨B, hB, z, hz, hx, hy, hc, hyz⟩
    exact (claim_3_1_strictlyRevealed_iff hX x y).1
      ⟨B, hB, z, hz, hx, hy, hc, lt_of_strongLT hyz⟩
  · rintro ⟨k, hx, hy⟩
    obtain rfl : x = D.bundle k := Subtype.ext hx
    obtain ⟨z, hz, hyz, hzm⟩ := exists_affordable_gt hX y.2 hy
    exact ⟨_, ⟨k, rfl⟩, ⟨z, hz⟩, hzm.le, le_refl (D.p k ⬝ᵥ D.x k), hy.le, ⟨k, rfl, rfl⟩, hyz⟩

/-- Condition 1) on p. 37: the budgets are comprehensive for the natural ordering. -/
theorem claim_3_1_comprehensive (D : Dataset κ X) :
    ∀ B ∈ D.toChoice.budgets,
      AbstractChoice.Comprehensive (fun x y : X => (y : ι → ℝ) ≤ x) B := by
  rintro _ ⟨k, rfl⟩ x hx y hxy
  exact (D.p_mono k hxy).trans hx

/-- Weak rationalization of the dataset is weak rationalization of its choice function. -/
theorem claim_3_1_weaklyRationalizes_iff (R : X → X → Prop) :
    D.toChoice.WeaklyRationalizes R ↔ D.WeaklyRationalizes R := by
  constructor
  · exact fun h k y hy => (h _ ⟨k, rfl⟩ ⟨k, rfl, rfl⟩).2 y hy
  · rintro h _ - _ ⟨k, rfl, rfl⟩
    exact ⟨le_refl (D.p k ⬝ᵥ D.x k), fun y hy => h k y hy⟩

/-- WARP is the weak axiom for the revealed preference pair of §2.3, p. 36. -/
theorem claim_3_1_warp_iff_section_2_3 (hX : IsConsumptionSpace X) :
    D.WARP ↔ ∀ x y : X, D.toChoice.Revealed x y →
      ¬ ∃ B ∈ D.toChoice.budgets, ∃ z ∈ B, y ∈ B ∧ x ∈ B ∧ y ∈ D.toChoice.choice B ∧
        (x : ι → ℝ) < z := by
  simp only [claim_3_1_strictlyRevealed_iff hX, claim_3_1_revealed_iff]
  exact ⟨fun h x y hxy hyx => claim_3_1_warp_iff.1 h ⟨x, y, hxy, hyx⟩,
    fun h k l hk hl => h (D.bundle k) (D.bundle l) ⟨k, rfl, hk⟩ ⟨l, rfl, hl⟩⟩

/-- The weak axiom of p. 19 for the choice function of the dataset implies WARP. -/
theorem claim_3_1_warp_of_weakAxiom (hX : IsConsumptionSpace X) (h : D.toChoice.WeakAxiom) :
    D.WARP := by
  intro k l hkl hlk
  have h1 : D.toChoice.Revealed (D.bundle k) (D.bundle l) :=
    (claim_3_1_revealed_iff _ _).2 ⟨k, rfl, hkl⟩
  by_cases hc : D.bundle k ∈ D.toChoice.choice (D.budget l)
  · obtain ⟨m, hm, he⟩ := hc
    obtain ⟨z, hz, hyz, hzm⟩ := exists_affordable_gt hX (D.mem k) hlk
    have hz' : (⟨z, hz⟩ : X) ∈ D.budget m := hm ▸ hzm.le
    have he' : D.x k = D.x m := congrArg Subtype.val he
    have : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      simp [dotProduct] at hlk
    exact (D.p_strictMono m (lt_of_strongLT hyz)).not_ge (he' ▸ hz')
  · exact h _ _ h1 ⟨_, ⟨l, rfl⟩, le_refl (D.p l ⬝ᵥ D.x l), hlk.le, ⟨l, rfl, rfl⟩, hc⟩

/-- The converse fails with three goods: two bundles, each costing the same at both price vectors.
So the axiom of p. 19 is not equivalent to WARP for demand data, contrary to p. 36. -/
theorem claim_3_1_weakAxiom_printed_false :
    ∃ D : Dataset (Fin 2) {x : Fin 3 → ℝ | 0 ≤ x}, D.WARP ∧ ¬ D.toChoice.WeakAxiom := by
  let D : Dataset (Fin 2) {x : Fin 3 → ℝ | 0 ≤ x} :=
    { x := ![![1, 0, 1], ![0, 1, 1]]
      p := ![![1, 1, 1], ![1, 1, 2]]
      mem := by simp [Pi.le_def, Fin.forall_fin_succ]
      price_pos := by simp [Fin.forall_fin_succ] }
  have hc : ∀ k l, D.p k ⬝ᵥ D.x l = D.p k ⬝ᵥ D.x k := by
    simp only [D, dotProduct, Fin.sum_univ_three]
    simp [Fin.forall_fin_succ]
  refine ⟨D, fun k l _ hlk => hlk.ne (hc l k), fun h => ?_⟩
  refine h (D.bundle 0) (D.bundle 1) ((claim_3_1_revealed_iff _ _).2 ⟨0, rfl, (hc 0 1).le⟩)
    ⟨_, ⟨1, rfl⟩, le_refl (D.p 1 ⬝ᵥ D.x 1), (hc 1 0).le, ⟨1, rfl, rfl⟩, ?_⟩
  rintro ⟨k, hk, he⟩
  have hk0 : k = 0 := by
    by_contra hk0
    have h1 : k = 1 := by lia
    have := congrFun (congrArg Subtype.val he) 0
    simp [bundle, D, h1] at this
  subst hk0
  have h2 : D.p 1 ⬝ᵥ ![3, 0, 0] ≤ D.p 1 ⬝ᵥ D.x 1 := by
    simp only [D, dotProduct, Fin.sum_univ_three]
    norm_num
  have h3 : (⟨![3, 0, 0], by simp [Pi.le_def, Fin.forall_fin_succ]⟩ :
      {x : Fin 3 → ℝ | 0 ≤ x}) ∈ D.budget 1 := h2
  rw [← hk] at h3
  have h4 : D.p 0 ⬝ᵥ ![3, 0, 0] ≤ D.p 0 ⬝ᵥ D.x 0 := h3
  simp only [D, dotProduct, Fin.sum_univ_three] at h4
  norm_num at h4

/-! ### Rationalization -/

/-- A preference relation weakly rationalizes the data iff every observed bundle is demanded at the
observed prices and expenditure, p. 35. -/
theorem claim_3_1_rationalizes_iff_demand {R : X → X → Prop} (hR : IsPreference R) :
    D.WeaklyRationalizes R ↔ ∀ k, D.bundle k ∈ demand R (D.p k) (D.p k ⬝ᵥ D.x k) := by
  refine forall_congr' fun k => ⟨fun h => ⟨le_refl _, fun y hy => ?_⟩, fun h y hy => ?_⟩
  · exact not_le.1 fun hc => hy.2 (h y hc)
  · exact hR.complete.not_strictPart_iff.1 fun hs => (h.2 y hs).not_ge hy

/-- A utility weakly rationalizes the data iff the preference it represents does, p. 35. -/
theorem claim_3_1_utilityRationalizes_iff {R : X → X → Prop} {u : (ι → ℝ) → ℝ}
    (hu : Represents (fun x : X => u x) R) : D.UtilityRationalizes u ↔ D.WeaklyRationalizes R :=
  forall_congr' fun _ => ⟨fun h y hy => (hu _ _).2 (h y y.2 hy),
    fun h y hy hp => (hu _ _).1 (h ⟨y, hy⟩ hp)⟩

/-- Without restrictions every dataset is weakly rationalizable, by complete indifference, p. 35. -/
theorem claim_3_1_indifference (D : Dataset κ X) :
    ∃ R : X → X → Prop, IsPreference R ∧ D.WeaklyRationalizes R :=
  ⟨fun _ _ => True, ⟨fun _ _ => Or.inl trivial, fun _ _ _ _ _ => trivial⟩, fun _ _ _ => trivial⟩

/-- A weak rationalization ranks `≽ᴿ`-related observations accordingly. -/
theorem WeaklyRationalizes.of_revealed {R : X → X → Prop} (h : D.WeaklyRationalizes R) {x y : X}
    (hxy : D.Revealed x y) : R x y := by
  obtain ⟨k, hx, hk⟩ := hxy
  obtain rfl : x = D.bundle k := Subtype.ext hx
  exact h k y hk

/-- Under local nonsatiation, `≻ᴿ`-related bundles are strictly ranked. -/
theorem WeaklyRationalizes.of_strictlyRevealed {R : X → X → Prop} (hR : IsPreference R)
    (hl : LocallyNonsatiated R) (h : D.WeaklyRationalizes R) {x y : X}
    (hxy : D.StrictlyRevealed x y) : StrictPart R x y := by
  obtain ⟨k, hx, hk⟩ := hxy
  obtain rfl : x = D.bundle k := Subtype.ext hx
  obtain ⟨z, hz, hs⟩ := exists_affordable_better hl y hk
  exact hR.trans.weak_strict (h k z hz.le) hs

/-- **Remark 3.2**, last part (Chambers-Echenique, p. 37): a locally nonsatiated weak
rationalization implies GARP. This holds for every set `X` of bundles. -/
theorem garp_of_locallyNonsatiated {R : X → X → Prop} (hR : IsPreference R)
    (hl : LocallyNonsatiated R) (h : D.WeaklyRationalizes R) : D.GARP := by
  rw [garp_iff_matrixGARP]
  have ht : TransitiveRel fun k l => R (D.bundle k) (D.bundle l) := fun _ _ _ => hR.trans _ _ _
  exact ht.acyclicPair.of_extends
    ⟨fun k l hkl => h.of_revealed ⟨k, rfl, excess_nonpos_iff.1 hkl⟩,
      fun k l hkl => h.of_strictlyRevealed hR hl ⟨k, rfl, excess_neg_iff.1 hkl⟩⟩

end Dataset

/-- Monotonic preferences on a consumption space are locally nonsatiated. -/
theorem locallyNonsatiated_of_monotonicPref (hX : IsConsumptionSpace X) {R : X → X → Prop}
    (h : MonotonicPref R) : LocallyNonsatiated R := by
  intro x ε hε
  obtain ⟨δ, h0, h1, hmem⟩ := hX.add_mem x x.2 ε hε
  refine ⟨⟨_, hmem⟩, (dist_pi_lt_iff hε).2 fun i => ?_, h _ _ fun i => ?_⟩
  · simpa [abs_of_pos h0] using h1
  · exact lt_add_of_pos_right _ h0

/-- Extension of a relation `Q` by a preference that is monotonic for `⟨ge, gt⟩`, when the lower
sets of `Q` are comprehensive: this is possible iff `Q` with "`x Q z` for some `z gt y`" is
acyclic. The proof of Theorem 2.19 in terms of relations. -/
theorem exists_monotonic_extension_iff {Y : Type*} {Q ge gt : Y → Y → Prop}
    (hrefl : ReflexiveRel ge) (htr : TransitiveRel ge) (hsub : ∀ x y, gt x y → ge x y)
    (hirr : IrreflexiveRel gt)
    (hr : ∀ x y z, gt x y → ge y z → gt x z) (hQ : ∀ x y z, Q x y → ge y z → Q x z) :
    (∃ R, IsPreference R ∧ (∀ x y, Q x y → R x y) ∧ (∀ x y, ge x y → R x y) ∧
      ∀ x y, gt x y → StrictPart R x y) ↔ AcyclicPair Q fun x y => ∃ z, gt z y ∧ Q x z := by
  constructor
  · rintro ⟨R, hR, h1, -, h3⟩
    exact hR.trans.acyclicPair.of_extends
      ⟨h1, fun x y ⟨z, hzy, hxz⟩ => hR.trans.weak_strict (h1 _ _ hxz) (h3 _ _ hzy)⟩
  · intro h
    have hchain : ∀ x y, ReflTransGen (fun x y => Q x y ∨ ge x y) x y →
        ge x y ∨ ∃ w z, ge x w ∧ ReflTransGen Q w z ∧ Q z y := by
      intro x y hxy
      induction hxy with
      | refl => exact Or.inl (hrefl x)
      | @tail b c _ hbc ih =>
        rcases ih with ih | ⟨w, z, hw, hc, hz⟩ <;> rcases hbc with hbc | hbc
        · exact Or.inr ⟨b, b, ih, ReflTransGen.refl, hbc⟩
        · exact Or.inl (htr _ _ _ ih hbc)
        · exact Or.inr ⟨w, b, hw, hc.tail hz, hbc⟩
        · exact Or.inr ⟨w, z, hw, hc, hQ _ _ _ hz hbc⟩
    have hac : AcyclicPair (fun x y => Q x y ∨ ge x y) gt := by
      intro x y hxy hyx
      rcases hchain x y hxy with hc | ⟨w, z, hw, hc, hz⟩
      · exact hirr y (hr _ _ _ hyx hc)
      · exact h w z hc ⟨y, hr _ _ _ hyx hw, hz⟩
    obtain ⟨R, hR, h1, h2⟩ := (theorem_1_5 fun x y hxy => Or.inr (hsub x y hxy)).2 hac
    exact ⟨R, hR, fun x y hxy => h1 x y (Or.inl hxy), fun x y hxy => h1 x y (Or.inr hxy), h2⟩

/-- **Theorem 3.1 for an arbitrary set of bundles**, in particular for a discrete one (Remark 3.3).
The data have a strictly monotonic weak rationalization iff the pair of `≽ᴿ` and "`x` is revealed
preferred to some bundle of `X` that is larger than `y`" is acyclic. -/
theorem strictlyMonotonic_rationalizable_iff (D : Dataset κ X) :
    (∃ R : X → X → Prop, IsPreference R ∧ StrictlyMonotonicPref R ∧ D.WeaklyRationalizes R) ↔
      AcyclicPair (fun x y : X => D.Revealed x y)
        fun x y : X => ∃ z : X, (y : ι → ℝ) < z ∧ D.Revealed x z := by
  rw [← exists_monotonic_extension_iff (Q := fun x y : X => D.Revealed x y)
    (ge := fun x y : X => (y : ι → ℝ) ≤ x) (gt := fun x y : X => (y : ι → ℝ) < x)
    (fun _ => le_rfl) (fun _ _ _ h h' => h'.trans h) (fun _ _ h => h.le) (fun _ => lt_irrefl _)
    (fun _ _ _ h h' => h'.trans_lt h) fun x y z ⟨k, hx, hk⟩ h => ⟨k, hx, (D.p_mono k h).trans hk⟩]
  constructor
  · rintro ⟨R, hR, hm, hD⟩
    refine ⟨R, hR, fun x y => hD.of_revealed, fun x y hxy => ?_, hm⟩
    rcases hxy.eq_or_lt with he | hlt
    · rw [Subtype.ext he]
      exact hR.refl x
    · exact (hm x y hlt).1
  · rintro ⟨R, hR, h1, -, h3⟩
    exact ⟨R, hR, h3, fun k y hy => h1 _ _ ⟨k, rfl, hy⟩⟩

variable {D : Dataset κ X}

/-- **Remark 3.2** (Chambers-Echenique, p. 37): GARP yields a strictly monotonic weak
rationalization, on any set of bundles. -/
theorem remark_3_2_strictlyMonotonic (h : D.GARP) :
    ∃ R : X → X → Prop, IsPreference R ∧ StrictlyMonotonicPref R ∧ D.WeaklyRationalizes R := by
  refine (strictlyMonotonic_rationalizable_iff D).2 ?_
  rintro x y hxy ⟨z, hxz, k, hy, hk⟩
  exact h x y (ReflTransGen.lift Subtype.val (fun _ _ => id) _ _ hxy)
    ⟨k, hy, (D.p_strictMono k hxz).trans_le hk⟩

/-- **Theorem 3.1 and Remark 3.2 together** (Chambers-Echenique, p. 37). For a dataset on a
consumption space the following are equivalent: a monotonic weak rationalization; a strictly
monotonic one; a locally nonsatiated one; GARP. -/
theorem remark_3_2 [Nonempty ι] (hX : IsConsumptionSpace X) (D : Dataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ MonotonicPref R ∧ D.WeaklyRationalizes R,
      ∃ R : X → X → Prop, IsPreference R ∧ StrictlyMonotonicPref R ∧ D.WeaklyRationalizes R,
      ∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R,
      D.GARP].TFAE := by
  tfae_have 4 → 2 := remark_3_2_strictlyMonotonic
  tfae_have 2 → 1 := fun ⟨R, hR, hm, h⟩ => ⟨R, hR, hm.monotonicPref, h⟩
  tfae_have 1 → 3 := fun ⟨R, hR, hm, h⟩ => ⟨R, hR, locallyNonsatiated_of_monotonicPref hX hm, h⟩
  tfae_have 3 → 4 := fun ⟨_, hR, hl, h⟩ => Dataset.garp_of_locallyNonsatiated hR hl h
  tfae_finish

/-- **Theorem 3.1** (Chambers-Echenique, p. 37): a dataset is weakly rationalizable by a monotonic
preference relation iff its revealed preference pair satisfies GARP. -/
theorem theorem_3_1 [Nonempty ι] (hX : IsConsumptionSpace X) (D : Dataset κ X) :
    (∃ R : X → X → Prop, IsPreference R ∧ MonotonicPref R ∧ D.WeaklyRationalizes R) ↔ D.GARP :=
  (remark_3_2 hX D).out 1 4

/-- Without goods Theorem 3.1 fails: `x ≫ x` holds vacuously, so nothing is monotonic, while GARP
holds. -/
theorem theorem_3_1_needs_goods : ∃ D : Dataset (Fin 1) {x : Fin 0 → ℝ | 0 ≤ x}, D.GARP ∧
    ¬ ∃ R : {x : Fin 0 → ℝ | 0 ≤ x} → {x : Fin 0 → ℝ | 0 ≤ x} → Prop,
      IsPreference R ∧ MonotonicPref R ∧ D.WeaklyRationalizes R := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => le_refl (0 : Fin 0 → ℝ), fun _ i => i.elim0⟩, ?_, ?_⟩
  · rintro x y - ⟨k, -, h⟩
    simp [dotProduct] at h
  · rintro ⟨R, -, hm, -⟩
    have := hm ⟨0, le_refl (0 : Fin 0 → ℝ)⟩ ⟨0, le_refl (0 : Fin 0 → ℝ)⟩ fun i => i.elim0
    exact this.2 this.1

/-- WARP is necessary for weak rationalization by a monotonic preference, p. 36. -/
theorem claim_3_1_warp_necessary (hX : IsConsumptionSpace X) {R : X → X → Prop}
    (hR : IsPreference R) (hm : MonotonicPref R) (h : D.WeaklyRationalizes R) : D.WARP :=
  (Dataset.garp_of_locallyNonsatiated hR (locallyNonsatiated_of_monotonicPref hX hm) h).warp

/-! ### Figure 3.1 -/

/-- The situation of Figure 3.1, p. 36: `x¹ = (2, 4)`, `p¹ = (1, 2)`, `x² = (4, 2)`,
`p² = (2, 1)`. -/
def figure_3_1 : Dataset (Fin 2) {x : Fin 2 → ℝ | 0 ≤ x} where
  x := ![![2, 4], ![4, 2]]
  p := ![![1, 2], ![2, 1]]
  mem := by simp [Pi.le_def, Fin.forall_fin_succ]
  price_pos := by simp [Fin.forall_fin_succ]

theorem figure_3_1_strict (k l : Fin 2) (h : k ≠ l) :
    figure_3_1.p k ⬝ᵥ figure_3_1.x l < figure_3_1.p k ⬝ᵥ figure_3_1.x k := by
  simp only [figure_3_1, dotProduct, Fin.sum_univ_two]
  revert k l
  simp only [Fin.forall_fin_two]
  norm_num

/-- **Figure 3.1** (Chambers-Echenique, pp. 35-36). The data violate WARP; every weakly
rationalizing preference is indifferent between the two bundles; no monotonic preference weakly
rationalizes them. -/
theorem claim_3_1_figure :
    ¬ figure_3_1.WARP ∧
      (∀ R, figure_3_1.WeaklyRationalizes R →
        IndiffPart R (figure_3_1.bundle 0) (figure_3_1.bundle 1)) ∧
      ¬ ∃ R, IsPreference R ∧ MonotonicPref R ∧ figure_3_1.WeaklyRationalizes R := by
  have h1 := figure_3_1_strict 0 1 (by decide)
  have h2 := figure_3_1_strict 1 0 (by decide)
  have hW : ¬ figure_3_1.WARP := fun h => h 0 1 h1.le h2
  exact ⟨hW, fun R h => ⟨h 0 (figure_3_1.bundle 1) h1.le, h 1 (figure_3_1.bundle 0) h2.le⟩,
    fun ⟨R, hR, hm, h⟩ => hW (claim_3_1_warp_necessary (isConsumptionSpace_nonneg _) hR hm h)⟩

/-- In general `≻ᴿ` is not the strict part of `≽ᴿ`, and `≽ᴿ` is not complete, p. 36. -/
theorem claim_3_1_not_strictPart :
    ¬ (∀ x y, figure_3_1.StrictlyRevealed x y ↔ StrictPart figure_3_1.Revealed x y) ∧
      ¬ CompleteRel figure_3_1.Revealed := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h (figure_3_1.x 0) (figure_3_1.x 1)).1 ⟨0, rfl, figure_3_1_strict 0 1 (by decide)⟩
    exact this.2 ⟨1, rfl, (figure_3_1_strict 1 0 (by decide)).le⟩
  · obtain ⟨k, hk, -⟩ := (h 0 0).elim id id
    have := congrFun hk 0
    revert this
    revert k
    simp [figure_3_1, Fin.forall_fin_two]

/-! ### Remark 3.3 -/

/-- The printed data of Remark 3.3, p. 37, on `ℤ²₊`. -/
def remark_3_3_data : Dataset (Fin 2) (integerBundles (Fin 2)) where
  x := ![![1, 2], ![2, 0]]
  p := ![![4, 3], ![5, 2]]
  mem := by
    rw [Fin.forall_fin_two]
    exact ⟨⟨![1, 2], by ext i; fin_cases i <;> simp⟩, ⟨![2, 0], by ext i; fin_cases i <;> simp⟩⟩
  price_pos := by simp [Fin.forall_fin_succ]

/-- **Remark 3.3** (Chambers-Echenique, pp. 37-38). For the printed data on `ℤ²₊`,
`p¹ · x² < p¹ · x¹` and `p² · x¹ < p² · x²`, so that WARP and GARP fail; no affordable bundle of
`ℤ²₊` is larger than the other observed one; and a strictly monotonic preference weakly
rationalizes the data. Hence
Theorem 3.1 fails on `ℤ²₊`. -/
theorem remark_3_3 :
    (remark_3_3_data.p 0 ⬝ᵥ remark_3_3_data.x 1 < remark_3_3_data.p 0 ⬝ᵥ remark_3_3_data.x 0 ∧
      remark_3_3_data.p 1 ⬝ᵥ remark_3_3_data.x 0 < remark_3_3_data.p 1 ⬝ᵥ remark_3_3_data.x 1) ∧
    ¬ remark_3_3_data.WARP ∧ ¬ remark_3_3_data.GARP ∧
    (∀ k l, k ≠ l → ¬ ∃ z ∈ integerBundles (Fin 2), remark_3_3_data.x l < z ∧
      remark_3_3_data.p k ⬝ᵥ z ≤ remark_3_3_data.p k ⬝ᵥ remark_3_3_data.x k) ∧
    ∃ R, IsPreference R ∧ StrictlyMonotonicPref R ∧ remark_3_3_data.WeaklyRationalizes R := by
  have h1 : remark_3_3_data.p 0 ⬝ᵥ remark_3_3_data.x 1 <
      remark_3_3_data.p 0 ⬝ᵥ remark_3_3_data.x 0 := by
    simp only [remark_3_3_data, dotProduct, Fin.sum_univ_two]
    norm_num
  have h2 : remark_3_3_data.p 1 ⬝ᵥ remark_3_3_data.x 0 <
      remark_3_3_data.p 1 ⬝ᵥ remark_3_3_data.x 1 := by
    simp only [remark_3_3_data, dotProduct, Fin.sum_univ_two]
    norm_num
  have hW : ¬ remark_3_3_data.WARP := fun h => h 0 1 h1.le h2
  refine ⟨⟨h1, h2⟩, hW, fun h => hW h.warp, ?_, ?_⟩
  · have key : ∀ k l, k ≠ l → ∀ a b : ℕ, remark_3_3_data.x l 0 ≤ a → remark_3_3_data.x l 1 ≤ b →
        remark_3_3_data.p k 0 * a + remark_3_3_data.p k 1 * b ≤
          remark_3_3_data.p k ⬝ᵥ remark_3_3_data.x k →
        (a : ℝ) = remark_3_3_data.x l 0 ∧ (b : ℝ) = remark_3_3_data.x l 1 := by
      simp only [remark_3_3_data, dotProduct, Fin.sum_univ_two, Fin.forall_fin_two]
      norm_num
      constructor
      · intro a b ha h
        have ha' : 2 ≤ a := by exact_mod_cast ha
        have h' : 4 * a + 3 * b ≤ 10 := by exact_mod_cast h
        exact ⟨by exact_mod_cast (show a = 2 by lia), by lia⟩
      · intro a b ha hb h
        have ha' : 1 ≤ a := by exact_mod_cast ha
        have hb' : 2 ≤ b := by exact_mod_cast hb
        have h' : 5 * a + 2 * b ≤ 10 := by exact_mod_cast h
        exact ⟨by exact_mod_cast (show a = 1 by lia), by exact_mod_cast (show b = 2 by lia)⟩
    rintro k l hkl ⟨_, ⟨z, rfl⟩, hlt, hp⟩
    have := key k l hkl (z 0) (z 1) (hlt.le 0) (hlt.le 1) (by
      simpa only [dotProduct, Fin.sum_univ_two] using hp)
    refine hlt.ne (funext fun i => ?_)
    fin_cases i
    · exact this.1.symm
    · exact this.2.symm
  · let u : (Fin 2 → ℝ) → ℝ := fun x => 4 * x 0 + min (2 * x 1) (x 1 + 2)
    refine ⟨fun x y => u y ≤ u x,
      (represents_self fun x : integerBundles (Fin 2) => u x).isPreference, ?_, ?_⟩
    · refine (claim_1_2_utility_strictlyMonotonic (represents_self _)).2 fun x y hxy => ?_
      have h0 : (x : Fin 2 → ℝ) 0 ≤ (y : Fin 2 → ℝ) 0 := hxy.le 0
      have h1 : (x : Fin 2 → ℝ) 1 ≤ (y : Fin 2 → ℝ) 1 := hxy.le 1
      have hne : (x : Fin 2 → ℝ) 0 < (y : Fin 2 → ℝ) 0 ∨ (x : Fin 2 → ℝ) 1 < (y : Fin 2 → ℝ) 1 := by
        by_contra hc
        push Not at hc
        refine hxy.ne (Subtype.ext (funext fun i => ?_))
        fin_cases i
        · exact le_antisymm h0 hc.1
        · exact le_antisymm h1 hc.2
      simp only [u]
      rcases min_cases (2 * (x : Fin 2 → ℝ) 1) ((x : Fin 2 → ℝ) 1 + 2) with h | h <;>
        rcases min_cases (2 * (y : Fin 2 → ℝ) 1) ((y : Fin 2 → ℝ) 1 + 2) with h' | h' <;>
        rcases hne with hne | hne <;> linarith [h.1, h.2, h'.1, h'.2]
    · have hu : ∀ k, u (remark_3_3_data.x k) = 8 := by
        simp only [u, remark_3_3_data, Fin.forall_fin_two]
        norm_num
      have key : ∀ k, ∀ a b : ℕ, remark_3_3_data.p k 0 * a + remark_3_3_data.p k 1 * b ≤
          remark_3_3_data.p k ⬝ᵥ remark_3_3_data.x k →
            (4 : ℝ) * a + min (2 * (b : ℝ)) ((b : ℝ) + 2) ≤ 8 := by
        have hb : ∀ a b : ℕ, (a = 0 ∧ b ≤ 5 ∨ a = 1 ∧ b ≤ 2 ∨ a = 2 ∧ b = 0) →
            (4 : ℝ) * a + min (2 * (b : ℝ)) ((b : ℝ) + 2) ≤ 8 := by
          rintro a b (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩)
          · have h' : (b : ℝ) ≤ 5 := by exact_mod_cast h
            have := min_le_right (2 * (b : ℝ)) (b + 2)
            push_cast
            linarith
          · have h' : (b : ℝ) ≤ 2 := by exact_mod_cast h
            have := min_le_left (2 * (b : ℝ)) (b + 2)
            push_cast
            linarith
          · norm_num
        simp only [remark_3_3_data, dotProduct, Fin.sum_univ_two, Fin.forall_fin_two]
        norm_num
        constructor
        · intro a b h
          have h' : 4 * a + 3 * b ≤ 10 := by exact_mod_cast h
          simpa using hb a b (by lia)
        · intro a b h
          have h' : 5 * a + 2 * b ≤ 10 := by exact_mod_cast h
          simpa using hb a b (by lia)
      rintro k ⟨_, z, rfl⟩ hp
      have := key k (z 0) (z 1) (by simpa only [dotProduct, Fin.sum_univ_two] using hp)
      exact this.trans (hu k).ge

/-! ### Unspent income -/

/-- The dataset with unspent income `m k`, treated as a further good with price `1`. -/
def Dataset.withMoney (D : Dataset κ X) (m : κ → ℝ) (hm : ∀ k, 0 ≤ m k) :
    Dataset κ {z : Option ι → ℝ | (fun i => z (some i)) ∈ X ∧ 0 ≤ z none} where
  x k := fun o => o.elim (m k) (D.x k)
  p k := fun o => o.elim 1 (D.p k)
  mem k := ⟨D.mem k, hm k⟩
  price_pos k o := by cases o <;> simp [D.price_pos]

omit [Fintype ι] in
theorem isConsumptionSpace_withMoney (hX : IsConsumptionSpace X) :
    IsConsumptionSpace {z : Option ι → ℝ | (fun i => z (some i)) ∈ X ∧ 0 ≤ z none} := by
  refine ⟨fun z hz o => ?_, fun z hz ε hε => ?_⟩
  · cases o with
    | none => exact hz.2
    | some i => exact hX.nonneg _ hz.1 i
  · obtain ⟨δ, h0, h1, h⟩ := hX.add_mem _ hz.1 ε hε
    exact ⟨δ, h0, h1, h, add_nonneg hz.2 h0.le⟩

/-- **Unspent income** (Chambers-Echenique, p. 35). If the consumer may leave income unspent and the
amount is not observed, every dataset is rationalizable: positive amounts exist for which the data
with the unspent income as a further good satisfy GARP, and then a strictly monotonic preference
over bundles and unspent income weakly rationalizes them. -/
theorem claim_3_1_unspent_income [Finite κ] (D : Dataset κ X) :
    ∃ (m : κ → ℝ) (hm : ∀ k, 0 < m k), (D.withMoney m fun k => (hm k).le).GARP ∧
      ∃ R, IsPreference R ∧ StrictlyMonotonicPref R ∧
        (D.withMoney m fun k => (hm k).le).WeaklyRationalizes R := by
  have := Fintype.ofFinite κ
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  set M : ℝ := ∑ k, ∑ l, |D.excess k l| + 1 with hM
  have hbd : ∀ k l, -M < D.excess k l := by
    intro k l
    have h1 := Finset.single_le_sum (f := fun l => |D.excess k l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
    have h2 := Finset.single_le_sum (f := fun k => ∑ l, |D.excess k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    linarith [neg_abs_le (D.excess k l)]
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ k, ∑ l, |D.excess k l| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let m : κ → ℝ := fun k => M * ((e k : ℕ) + 1)
  have hm : ∀ k, 0 < m k := fun k => by positivity
  have hex : ∀ k l, (D.withMoney m fun k => (hm k).le).excess k l =
      (m l - m k) + D.excess k l := by
    intro k l
    simp [Dataset.excess, Dataset.withMoney, dotProduct, Fintype.sum_option]
  have hidx : ∀ k l, (D.withMoney m fun k => (hm k).le).excess k l ≤ 0 →
      (e l : ℕ) ≤ (e k : ℕ) := by
    intro k l h
    by_contra hc
    have h1 : ((e k : ℕ) : ℝ) + 1 ≤ (e l : ℕ) := by exact_mod_cast not_le.1 hc
    rw [hex] at h
    have h2 : M ≤ m l - m k := by
      simp only [m]
      nlinarith
    linarith [hbd k l]
  have hG : (D.withMoney m fun k => (hm k).le).GARP := by
    rw [Dataset.garp_iff_matrixGARP]
    have ht : TransitiveRel fun k l => (e l : ℕ) ≤ (e k : ℕ) := fun _ _ _ h h' => h'.trans h
    refine ht.acyclicPair.of_extends ⟨hidx, fun k l h => ⟨hidx k l h.le, fun hc => ?_⟩⟩
    have : k = l := e.injective (Fin.ext (le_antisymm hc (hidx k l h.le)))
    subst this
    exact h.ne (Dataset.excess_self k)
  exact ⟨m, hm, hG, remark_3_2_strictlyMonotonic hG⟩

end CE.RationalDemand
